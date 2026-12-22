import SelectedMetricLattice

/-!
# Squared Euclidean distortion from a bounded entrywise error
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E]

variable {R : Type} [Fintype R]

def quad (x : R → ℂ) := ∑ i, ‖x i‖^2

def cost (M : Matrix R R ℂ) := ∑ i, quad (M i)

theorem quad_nonneg (x : R → ℂ) : 0 ≤ quad x := by unfold quad; positivity

theorem cost_nonneg (M : Matrix R R ℂ) : 0 ≤ cost M :=
  sum_nonneg fun _ _ => quad_nonneg _

theorem quad_real (T : ℝ) (x : R → ℂ) : quad (T • x) = T^2 * quad x := by
  simp [quad, Pi.smul_apply, mul_pow, ← mul_sum, sq_abs]

theorem quad_diff (x y : R → ℂ) : quad x ≤ 2 * quad y + 2 * quad (x-y) := by
  simp only [quad,mul_sum,← sum_add_distrib,Pi.sub_apply]
  refine sum_le_sum fun i _ => ?_
  have h : ‖x i‖ ≤ ‖y i‖ + ‖x i-y i‖ := by
    simpa using norm_add_le (y i) (x i - y i)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖y i‖ - ‖x i-y i‖)]

theorem quad_bound (M : Matrix R R ℂ) (x : R → ℂ) :
    quad (M.mulVec x) ≤ cost M * quad x := by
  unfold cost
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h : ‖M.mulVec x i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
    change ‖∑ j, M i j * x j‖ ≤ _
    simpa [norm_mul] using norm_sum_le univ (fun j => M i j * x j)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖M i j‖) (fun j => ‖x j‖))

theorem inverse_bound [DecidableEq R] (Q : Matrix R R ℂ) (hQ : IsUnit Q.det) (x : R → ℂ) :
    quad x ≤ cost Q⁻¹ * quad (Q.mulVec x) := by
  simpa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul Q hQ] using quad_bound Q⁻¹ (Q.mulVec x)

theorem cost_entry_bound {D : Matrix R R ℂ} {U : ℝ} (h : ∀ i j, ‖D i j‖ ≤ U) :
    cost D ≤ (Fintype.card R:ℝ)^2 * U^2 := by
  calc
    _ ≤ ∑ _ : R, ∑ _ : R, U^2 := sum_le_sum fun i _ =>
      sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by simp [sq,mul_assoc]


theorem compare [DecidableEq R] (Q A : Matrix R R ℂ)
    (hQ : IsUnit Q.det) {T : ℝ}
    (h : 4*(1+cost (A - T • Q))*cost Q⁻¹ ≤ T^2) (x : R → ℂ) :
    T^2 * quad (Q.mulVec x) / 4 ≤ 2*quad x + quad (A.mulVec x) ∧
      2*quad x + quad (A.mulVec x) ≤ 3 * T^2 * quad (Q.mulVec x) := by
  have hz : 0 ≤ quad x := quad_nonneg _
  have hp := inverse_bound Q hQ x
  have hc := cost_nonneg (A - T • Q)
  have ht := mul_le_mul_of_nonneg_right h (quad_nonneg (Q.mulVec x))
  have hv := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*(1 + cost (A - T • Q)) by positivity)
  have hd := quad_bound (A - T • Q) x
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec] at hd
  have h₁ := quad_diff (A.mulVec x) (T • Q.mulVec x)
  have h₂ := quad_diff (T • Q.mulVec x) (A.mulVec x)
  have hn (u v : R → ℂ) : quad (u-v) = quad (v-u) := by
    unfold quad
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  rw [quad_real] at h₁ h₂
  rw [hn] at h₂
  constructor <;> linarith only [hz,ht,hv,hd,h₁,h₂]

#print axioms compare
end ErdosWoods.Comparison.Orders.Metric
