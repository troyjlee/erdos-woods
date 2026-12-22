import SpectralGram

/-!
# Weighted prediction errors for integral row tests
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I : Type} [Fintype I] {E : Type} [Field E]
  (M : Matrix I I (𝓞 E)) (S : I → ℝ) (σ : E →+* ℂ)

def weighted : Matrix I I ℂ :=
  Matrix.of fun i k => σ (M i k:E) * (S k : ℂ)

theorem prediction (p : I → Finset I) (i : I) :
    ∃ c : I → ℂ, (∀ j, j ∉ p i → c j = 0) ∧
      ∑ k, ‖(σ (M i k:E) - ∑ j,c j * σ (M j k:E)) * (S k:ℂ)‖^2 ≤
        exp (2 * gs (weighted M S σ) p i) := by
  let A := weighted M S σ
  obtain ⟨c,hc,he⟩ := perp_exists A p i
  have h (k : I) : (σ (M i k:E) - ∑ j,c j * σ (M j k:E)) * (S k:ℂ) =
      perp A p i k := by
    rw [he]
    simp only [sub_mul,sum_mul,mul_assoc]
    rfl
  refine ⟨c,hc,?_⟩
  simp only [h]
  rw [← EuclideanSpace.norm_sq_eq,gs,show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul]
  by_cases hp : ‖perp A p i‖ = 0
  · rw [hp, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · exact le_of_eq (by rw [exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))])

variable [LinearOrder I]

theorem weighted_det (h : M.det = 1) :
    (weighted M S σ).det = ∏ k, (S k : ℂ) := by
  let f := σ.comp (algebraMap (𝓞 E) E)
  have he : weighted M S σ = f.mapMatrix M * Matrix.diagonal (fun k => (S k:ℂ)) := by
    ext i k
    rw [Matrix.mul_diagonal]
    rfl
  rw [he,Matrix.det_mul,← RingHom.map_det,h,map_one,one_mul,det_diagonal]

theorem weighted_ne (h : M.det = 1) (hp : ∀ i, 0 < S i) :
    (weighted M S σ).det ≠ 0 := by
  rw [weighted_det M S σ h]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => Complex.ofReal_ne_zero.mpr (hp k).ne'

theorem weighted_sum (h : M.det = 1) (hp : ∀ i, 0 < S i) :
    ∑ i, gs (weighted M S σ) earlier i = ∑ i, log (S i) := by
  rw [gs_sum _ (weighted_ne M S σ h hp),weighted_det M S σ h,norm_prod,
    Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (hp k).ne'))]
  exact sum_congr rfl fun i _ => by simp [abs_of_pos (hp i)]

#print axioms prediction
#print axioms weighted_sum

end ErdosWoods.Comparison.Orders.Metric
