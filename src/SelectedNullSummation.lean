import SelectedNullReverse
import SelectedNullBounds

/-!
# Removing the cutoff from the oscillatory part

The subinterval on which a clipped dilation is active begins at the
left cell boundary. Thus the bound from integration by parts is
uniform in the dilation, and Λ(m)/m² is summable.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

theorem rows_dominated {F : ℕ → ℕ → ℝ} {g B : ℕ → ℝ} {cut : ℕ → ℕ}
    (hcut : Tendsto cut atTop atTop)
    (hB : Summable B) (hn : ∀ n, 0 ≤ B n)
    (hg : ∀ n, 0 < n → Tendsto (fun i => F i n) atTop (𝓝 (g n))) (h0 : g 0 = 0)
    (hF : ∀ i n, 0 < n → n ≤ cut i → |F i n| ≤ B n) :
    Tendsto (fun i => rows (cut i) (F i)) atTop (𝓝 (∑' n, g n)) := by
  let U (i n : ℕ) := if 0 < n ∧ n ≤ cut i then F i n else 0
  have hu (i : ℕ) : (∑' n, U i n) = rows (cut i) (F i) := by
    rw [tsum_eq_sum (s:=range (cut i+1)) (fun n h => by
      unfold U;rw [ite_eq_right];simp only [mem_range] at h;omega),sum_range_succ']
    simp only [U,lt_self_iff_false,false_and,↓reduceIte,add_zero,rows]
    exact sum_congr rfl fun j hj => ite_eq_left ⟨Nat.succ_pos _,mem_range.mp hj⟩
  simp_rw [← hu]
  refine tendsto_tsum_of_dominated_convergence hB (fun n => ?_) (.of_forall fun i n => ?_)
  · rcases eq_or_ne n 0 with rfl|hp
    · simp [U,h0]
    refine (hg n (Nat.pos_of_ne_zero hp)).congr' ?_
    filter_upwards [hcut.eventually (eventually_ge_atTop n)] with i hi
    exact (ite_eq_left ⟨Nat.pos_of_ne_zero hp,hi⟩).symm
  unfold U;rw [Real.norm_eq_abs]
  split
  · next h => exact hF i n h.1 h.2
  rw [abs_zero];exact hn n

namespace Packet

variable {k : Mode} {f : ℕ → ℝ} {cut : ℕ → ℕ} (P : Packet k f cut)
  {N m n : ℕ} {B : ℝ}

theorem high_bdd (hb : 0 ≤ B) (hB : ∀ m z, |P.P m z| ≤ B)
    (hn : 0 < n) (N m : ℕ) :
    |discount m * increment (P.P m) (clip N m n) (clip N m (n+1:ℕ))| ≤
      discount m * (2*B / (n:ℝ)^2) := by
  rw [abs_mul,abs_of_nonneg (discount_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (discount_pos _)
  rw [clip,clip]
  have h : (n:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.le_succ n
  rcases le_total (N/(m:ℝ)) (n:ℝ) with ht|ht
  · rw [min_eq_right ht,min_eq_right (ht.trans h),increment,sub_self,abs_zero]
    positivity
  rw [min_eq_left ht]
  exact increment_bound (P.P_cont _) (by positivity) (le_min h ht) (hB _)

theorem high_limit (hn : 0 < n) :
    Tendsto (fun i => P.highRow (cut i) n) atTop
      (𝓝 (increment P.Q n (n+1:ℕ))) := by
  obtain ⟨B,hB⟩ := P.P_bound
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  rw [← (P.pairing (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (↑(n+1:ℕ):ℝ))).tsum_eq]
  refine rows_dominated (F:=fun i m => discount m * increment (P.P m)
    (clip (cut i) m n) (clip (cut i) m (n+1:ℕ))) P.grow
    (disc_summable.mul_right (2*B/(n:ℝ)^2))
    (fun m => mul_nonneg (discount_pos _) (by positivity)) (fun m hm => ?_)
    (by simp [discount]) (fun i m _ _ => P.high_bdd hb hB hn _ _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [P.grow.eventually (eventually_ge_atTop ((n+1)*m))] with i hi
  have ht : (↑(n+1:ℕ):ℝ) ≤ cut i / (m:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hi)
  rw [clip,clip,min_eq_left ht,min_eq_left ((show (n:ℝ) ≤ ↑(n+1:ℕ) by
    exact_mod_cast Nat.le_succ n).trans ht)]

theorem high_envelope :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
      ∀ (N n : ℕ), 0 < n → |P.highRow N n| ≤ B n := by
  obtain ⟨C,hC⟩ := P.P_bound
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  let D := ∑' m, discount m
  have hd : 0 ≤ D := tsum_nonneg discount_pos
  refine ⟨fun n => D * (2*C*(1/(n:ℝ)^2)),
    ((summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (2*C)).mul_left D,
    fun n => by positivity,fun N n hn => ?_⟩
  refine (rows_abs _ _).trans ((rows_le (fun m _ _ => P.high_bdd hc hC hn N m)).trans ?_)
  dsimp only
  simp only [rows,mul_one_div,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := disc_summable.sum_le_tsum (range (N+1)) (fun i _ => discount_pos i)
  simpa only [Finset.sum_range_succ',show discount 0 = 0 by simp [discount],add_zero] using h

end Packet
end ErdosWoods.Comparison.Orders.Null
