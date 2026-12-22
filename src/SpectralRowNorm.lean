import SpectralPairedPivots

/-!
# Upper bounds for the actual Gram–Schmidt predictions
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical
variable {I K : Type} [Field K] [NumberField K] [Fintype I] [LinearOrder I]
    (M : Matrix I I (𝓞 K)) (S : I → ℝ) (σ : K →+* ℂ)

theorem gs_le_row (A : Matrix I I ℂ) (ha : A.det ≠ 0) (i : I)
    {d : ℝ} (hd : (∑ k, ‖A i k‖^2) ≤ exp (2*d)) :
    gs A earlier i ≤ d := by
  refine (Real.log_le_iff_le_exp (perp_pos A ha i)).mpr ?_
  refine le_trans (perp_min A earlier i (x:=vec A i) (by simp)) ?_
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [EuclideanSpace.norm_sq_eq]
  rw [show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul] at hd
  exact hd

omit [NumberField K] in
theorem weighted_le_row (hm : M.det = 1) (hs : ∀ i, 0 < S i) (i : I)
    {d : ℝ} (hd : (∑ k, ‖σ (M i k:K)‖^2 * (S k)^2) ≤ exp (2*d)) :
    gs (weighted M S σ) earlier i ≤ d := by
  refine gs_le_row _ (weighted_ne M S σ hm hs) i ?_
  simpa only [weighted,of_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] using hd

omit [NumberField K] in
theorem weighted_residual (hm : M.det = 1) (hs : ∀ i, 0 < S i)
    {d : ℝ} (hg : ∀ i, gs (weighted M S σ) earlier i ≤ d) (i : I) :
    (∑ k, log (S k)) - (Fintype.card I - 1:ℝ) * d ≤ gs (weighted M S σ) earlier i := by
  have h := sum_le_sum (s:=univ.erase i) (fun j _ => hg j)
  rw [sum_erase_eq_sub (mem_univ i),weighted_sum M S σ hm hs,sum_const,
    card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr
      (show Nonempty I from ⟨i⟩)),Nat.cast_one] at h
  linarith

#print axioms weighted_le_row
#print axioms weighted_residual

end ErdosWoods.Comparison.Orders.Metric
