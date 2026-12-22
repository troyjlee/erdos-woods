import SelectedNullMobius

/-!
# Vanishing slope in odd Möbius inversion

The linear correction can be delayed beyond the marked core because
the slope contributed by odd inverse coefficients tends to zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open scoped ArithmeticFunction.Moebius

theorem inv_conv (c : ℕ → ℝ) (hc : ∀ m n, c (m*n) = c m * c n) (h1 : c 1 = 1)
    (n : ℕ) : conv (invChi c) c n = if n=1 then 1 else 0 := by
  have h : conv (invChi c) c n = (∑ d ∈ n.divisors, (μ d:ℝ))*c n := by
    rw [conv,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [invChi,mul_assoc,← hc,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [h,mu_sum]
  split
  · next hn => rw [hn,h1,one_mul]
  rw [zero_mul]

def oddError (N n : ℕ) := rows (N/n) oddChar - (N:ℝ)/n/2

theorem oddError_bdd (N n : ℕ) (hn : 0 < n) : |oddError N n| ≤ 1 := by
  have h := residue_bound N n hn
  have h' := residue_bound (N/n) 2 (by decide)
  rw [oddError,oddChar_rows]
  unfold residue at *
  push_cast at h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem oddError_mean : Tendsto (fun N : ℕ =>
    rows N (fun n => invChi oddChar n * oddError N n) / N) atTop (𝓝 0) := by
  refine odd_inv_mean.transfer (D:=1) zero_le_one (fun N => ?_) oddError zero_le_one
    (fun N n hn _ => oddError_bdd N n hn) ?_
  · rw [one_mul,← mul_one (N:ℝ),← rows_const]
    exact rows_le fun _ _ _ => invChi_bound odd_bdd _
  intro K hK
  refine ⟨fun j => rows (j/K) oddChar - (j:ℝ)/K/2,fun N n hn _ => ?_⟩
  dsimp only [oddError]
  rw [mesh_div K N n hK,sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,
    abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
    (quotient_mesh K N n hK hn)

theorem odd_slope :
    Tendsto (fun N : ℕ => rows N (fun n => invChi oddChar n/n)) atTop (𝓝 0) := by
  have ht := ((const_over 1).sub oddError_mean).const_mul 2
  rw [sub_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hm : rows N (fun n => invChi oddChar n * rows (N/n) oddChar) = 1 := by
    rw [← rows_conv]
    simp only [inv_conv oddChar oddChar_mul (by simp [oddChar]),rows,Nat.add_eq_right,
      sum_ite_eq',mem_range,hn,↓reduceIte]
  have he : rows N (fun n => invChi oddChar n * oddError N n) =
      1 - N/2*rows N (fun n => invChi oddChar n/n) := by
    rw [← hm,← rows_mul,← rows_sub]
    exact rows_congr fun n _ _ => by unfold oddError;ring
  rw [he]
  field_simp
  ring
end ErdosWoods.Comparison.Orders.Null
