import SpectralRowNorm

/-!
# Comparing any admissible row forecast with the orthogonal residual
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical
variable {I K : Type} [Field K] [NumberField K] [Fintype I] [LinearOrder I]
    (M : Matrix I I (𝓞 K)) (S : I → ℝ) (σ : K →+* ℂ)

theorem gs_le_forecast (A : Matrix I I ℂ) (ha : A.det ≠ 0) (i : I)
    (c : I → ℂ) (hc : ∀ j, j ∉ earlier i → c j = 0) {d : ℝ}
    (hd : (∑ k, ‖A i k - ∑ j, c j * A j k‖^2) ≤ exp (2*d)) :
    gs A earlier i ≤ d := by
  let w := ∑ j, c j • vec A j
  have hw : vec A i - (vec A i - w) ∈ previous A earlier i := by
    rw [sub_sub_cancel]
    exact (previous_iff ..).mpr ⟨c,hc,rfl⟩
  refine (Real.log_le_iff_le_exp (perp_pos A ha i)).mpr
    ((perp_min A earlier i hw).trans ?_)
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [EuclideanSpace.norm_sq_eq]
  rw [show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul] at hd
  simpa [w,vec] using hd

omit [NumberField K] in
theorem weighted_forecast (hm : M.det = 1) (hs : ∀ i, 0 < S i)
    (i : I) (c : I → ℂ) (hc : ∀ j, j ∉ earlier i → c j = 0) {d : ℝ}
    (hd : (∑ k, ‖(σ (M i k:K) - ∑ j, c j * σ (M j k:K)) * (S k:ℂ)‖^2) ≤ exp (2*d)) :
    gs (weighted M S σ) earlier i ≤ d := by
  refine gs_le_forecast _ (weighted_ne M S σ hm hs) i c hc ?_
  simpa only [weighted,of_apply,sub_mul,sum_mul,mul_assoc] using hd

#print axioms weighted_forecast

end ErdosWoods.Comparison.Orders.Metric
