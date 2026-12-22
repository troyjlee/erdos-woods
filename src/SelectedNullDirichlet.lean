import SelectedNullDivision
import SelectedNullCharacter

/-!
# Mertens' limit for the nonprincipal mode

Use the convolution with χ(n)/n and transfer PNT cancellation to its
bounded normalized tail. No zero-free-region estimate is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.vonMangoldt

def conv (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, f d * g (n/d)

theorem rows_conv (N : ℕ) (f g : ℕ → ℝ) :
    rows N (conv f g) = rows N (fun n => f n * rows (N/n) g) := by
  suffices ∀ n M : ℕ, n ≤ M → rows n (conv f g) =
      rows M (fun d => f d * rows (n/d) g) from this N N le_rfl
  intro n
  induction n with
  | zero => intro M _;simp [rows]
  | succ n ih =>
    intro M hM
    have h : conv f g (n+1) = rows M (fun d => if d ∣ n+1 then f d * g ((n+1)/d) else 0) := by
      have he : {d ∈ range (M+1) | d ∣ n+1} = (n+1).divisors := by
        ext d
        rw [mem_filter,mem_range,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
          ⟨by have := Nat.le_of_dvd (Nat.succ_pos n) h.1;omega,h.1⟩⟩
      rw [conv,← he,sum_filter,sum_range_succ',rows]
      simp
    rw [rows_succ,ih M (by omega),h,← rows_add]
    refine rows_congr fun d _ _ => ?_
    rw [Nat.succ_div]
    split
    · rw [rows_succ,mul_add]
    simp

theorem character_conv (n : ℕ) :
    conv (fun m => Λ m * chi m / m) (fun j => chi j / (j:ℝ)) n =
    log n / (n:ℝ) * chi n := by
  rw [conv,← ArithmeticFunction.vonMangoldt_sum,Finset.sum_div,Finset.sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have ht : (d:ℝ)*↑(n/d:ℕ) = n := by exact_mod_cast he
  rw [div_mul_div_comm,ht,mul_assoc,← chi_mul,he]
  ring

def twistTail (N n : ℕ) := (N:ℝ) / n * (twistSum (N/n) - π/4)

theorem twistTail_bound (N n : ℕ) (hn : 0 < n) : |twistTail N n| ≤ 1 := by
  rw [twistTail,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/n)]
  refine (mul_le_mul_of_nonneg_left (partial_error _) (by positivity : 0 ≤ (N:ℝ)/n)).trans ?_
  rw [mul_one_div,div_le_one (by positivity),div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ N hn).le

theorem twistTail_limit :
    Tendsto (fun N : ℕ => rows N (fun m => Λ m * chi m * twistTail N m) / N)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,_,h⟩ := pnt_abs
  refine pnt_twisted.transfer hD.le h twistTail zero_le_one (fun N n hn _ =>
    twistTail_bound N n hn) ?_
  intro K hK
  refine ⟨fun j => (j:ℝ)/K * (twistSum (j/K)-π/4),fun N n hn _ => ?_⟩
  dsimp only [twistTail]
  rw [mesh_div K N n hK,← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ((partial_error _).trans ?_)).trans
    (quotient_mesh K N n hK hn)
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.succ_pos _

theorem twisted : Tendsto (fun N : ℕ =>
    rows N (fun m => Λ m * chi m / m)) atTop (𝓝 (4*phi (1/4))) := by
  have H := (log_limit.sub twistTail_limit).div_const (π/4)
  rw [show (π*phi (1/4)-0) / (π/4) = 4*phi (1/4) by rw [sub_zero];field_simp] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have h : rows N (fun n => log n / n * chi n) =
      rows N (fun m => Λ m * chi m / m * twistSum (N/m)) :=
    (rows_congr (fun n _ _ => (character_conv n).symm)).trans (rows_conv _ _ _)
  rw [h,div_eq_iff (by positivity : π/4 ≠ (0:ℝ)),mul_comm,← rows_mul]
  simp only [div_eq_mul_inv,mul_comm _ (N:ℝ)⁻¹]
  rw [← rows_mul,← rows_sub]
  refine rows_congr fun n hn _ => ?_
  rw [twistTail]
  field_simp
  ring
end ErdosWoods.Comparison.Orders.Null
