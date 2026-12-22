import SpectralAfter

/-!
# Comparing graph residuals to prescribed residuals by a change of columns
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I R : Type} [Fintype I] [Fintype R]
  {E : Type} [Field E] [NumberField E] (Y : I → R → 𝓞 E) (b : I → ℝ)
  (A : Matrix R R (𝓞 E)) (σ : E →+* ℂ)

variable {p : I ⊕ R → Finset (I ⊕ R)} {q : R → Finset R} {j : R}

variable {Q U : Matrix R R ℂ}

omit [Fintype I] [NumberField E] in
theorem transfer_iff [DecidableEq R] (hQ : IsUnit Q.det) (hu : U * Q = mapped A σ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖perp U q j‖ ≤ t ↔
    ∀ z : R → ℂ, (∀ i ∈ q j, mapped A σ i ⬝ᵥ z = 0) →
      ‖mapped A σ j ⬝ᵥ z‖ ≤ t * √(quad (Q.mulVec z)) := by
  have he (z : R → ℂ) (k : R) : mapped A σ k ⬝ᵥ z = U k ⬝ᵥ Q.mulVec z := by
    exact congrFun ((mulVec_mulVec z U Q).trans (by rw [hu])).symm k
  simp only [perp_le_iff U q j ht,he]
  refine ⟨fun h z => h _,fun h z => ?_⟩
  have hh := h (Q⁻¹.mulVec z)
  rwa [mulVec_mulVec,mul_nonsing_inv Q hQ,one_mulVec] at hh

theorem root_range {H v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : exp (-2) * v ≤ exp (-2*H) * w ∧ exp (-2*H) * w ≤ exp 2 * v) :
    exp (H-1) * √v ≤ √w ∧ √w ≤ exp (H+1) * √v := by
  have he : exp (2*H)*exp (-2*H) = 1 := by
    rw [← exp_add,show 2*H + -2*H = 0 by ring,exp_zero]
  have a := mul_le_mul_of_nonneg_left h.1 (exp_pos (2*H)).le
  have b := mul_le_mul_of_nonneg_left h.2 (exp_pos (2*H)).le
  rw [← mul_assoc,←mul_assoc,he,one_mul,←exp_add] at a b
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hw,mul_pow,sq_sqrt hv,sq,←exp_add,show H-1+(H-1) = 2*H + -2 by ring]
    exact a
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hw,mul_pow,sq_sqrt hv,sq,←exp_add,show H+1+(H+1) = 2*H + 2 by ring]
    exact b

variable [DecidableEq I] [DecidableEq R] {H : ℝ}

omit [NumberField E] in
theorem after_range (h : After p q j) (hQ : IsUnit Q.det) (hu : U * Q = mapped A σ)
    (hR : ∀ z, exp (H-1) * √(quad (Q.mulVec z)) ≤ √(quad (onGraph Y b σ z)) ∧
      √(quad (onGraph Y b σ z)) ≤ exp (H+1) * √(quad (Q.mulVec z))) :
    ‖perp U q j‖ ≤ exp (H+1) * ‖perp (weighted (stack Y A) (scales b) σ) p (.inr j)‖ ∧
    ‖perp (weighted (stack Y A) (scales b) σ) p (.inr j)‖ ≤ exp (1-H) * ‖perp U q j‖ := by
  let x := ‖perp (weighted (stack Y A) (scales b) σ) p (.inr j)‖
  let w := ‖perp U q j‖
  have hx : 0 ≤ x := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hx' := (after_iff Y b A σ h hx).mp le_rfl
  have hw' := (transfer_iff A σ (q:=q) (j:=j) hQ hu hw).mp le_rfl
  constructor
  · refine (transfer_iff A σ hQ hu (by positivity)).mpr fun z hz => (hx' z hz).trans ?_
    rw [mul_comm (exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR z).2 hx
  · refine (after_iff Y b A σ h (by positivity)).mpr fun z hz => (hw' z hz).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (hR z).1 (by positivity))
    rw [mul_mul_mul_comm,←exp_add,show 1-H+(H-1) = 0 by ring,exp_zero,one_mul]

#print axioms after_range

end ErdosWoods.Comparison.Orders.Metric
