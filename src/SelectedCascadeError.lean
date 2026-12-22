import SelectedCascadeShadow
/-! Entrywise errors absorb into a uniform quadratic margin on the entire test space. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

theorem linear_err {w : D → ℂ} {δ : ℝ} (h : ∀ i, ‖w i‖ ≤ δ) (x : D → ℂ) :
    2 * (x ⬝ᵥ w).re ≤ δ * (Fintype.card D + size x) := by
  rw [size_eq,dotProduct,Complex.re_sum,mul_sum,show (Fintype.card D : ℝ) = ∑ _ : D, (1:ℝ) from by simp,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hz : (x i*w i).re ≤ ‖x i‖ * δ := (Complex.re_le_norm (x i*w i)).trans (by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
  have hd : 0 ≤ δ := (norm_nonneg _).trans (h i)
  nlinarith only [hz,mul_nonneg hd (sq_nonneg (1-‖x i‖))]

theorem quad_err {Z : Matrix D D ℂ} {δ : ℝ} (h : ∀ i j, ‖Z i j‖ ≤ δ) (x : D → ℂ) :
    (x ⬝ᵥ Z *ᵥ x).re ≤ δ * Fintype.card D * size x := by
  have he (i j) : (x i * (Z i j * x j)).re ≤
      δ / 2 * (‖x i‖^2 + ‖x j‖^2) := by
    have hz := Complex.re_le_norm (x i * (Z i j * x j))
    rw [norm_mul,norm_mul] at hz
    have hd : 0 ≤ δ := (norm_nonneg _).trans (h i j)
    nlinarith only [hz,mul_nonneg hd (sq_nonneg (‖x i‖-‖x j‖)),
      mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (norm_nonneg (x i)) (norm_nonneg (x j)))]
  simp only [mulVec,dotProduct,mul_sum,Complex.re_sum]
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))) ?_
  simp only [size_eq,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  apply le_of_eq
  ring

theorem approx_err {w v : D → ℂ} {Z W : Matrix D D ℂ} {δ : ℝ}
    (h : ∀ i, ‖w i-v i‖ ≤ δ) (hz : ∀ i j, ‖W i j-Z i j‖ ≤ δ) (x : D → ℂ) :
    test w Z x ≤ test v W x + δ * Fintype.card D +
      δ * (1 + Fintype.card D) * size x := by
  have h₁ := linear_err (w:=w-v) h x
  have h₂ := quad_err (Z:=W-Z) hz x
  rw [dotProduct_sub,Complex.sub_re] at h₁
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at h₂
  unfold test
  linarith only [h₁,h₂]

#print axioms approx_err
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
