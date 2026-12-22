import SelectedMetricBlocks

/-!
# Integral approximation to the full coordinate metric, including marked rows

The common logarithmic scale works for every embedding. Each cleared
marked row is no larger than its allowed fraction of the frame bound.
A full block of auxiliary integral rows supplies a lower bound without
requiring any independence among the marked rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E]

open Filter
variable {R ρ : Type} [Fintype R] [Fintype ρ]

theorem normalize {T V W Z : ℝ} (ht : 0 < T) (hz : 0 ≤ Z)
    (hv : T^2*Z/4 ≤ V ∧ V ≤ 3*T^2*Z)
    (hw : 0 ≤ W) (hw' : W ≤ T^2*Z) :
    exp (-2)*Z ≤ exp (-2*log T)*(V+W) ∧
      exp (-2*log T)*(V+W) ≤ exp 2*Z := by
  have he : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  rw [exp_neg,show -2*log T = -(log T + log T) by ring,exp_neg,exp_add,exp_log ht]
  constructor
  · calc
      _ ≤ (4:ℝ)⁻¹ * Z :=
        mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he) hz
      _ ≤ _ := by
        field_simp
        linarith [hv.1]
  · calc
      _ ≤ 4*Z := by field_simp; linarith [hv.2]
      _ ≤ _ := mul_le_mul_of_nonneg_right he hz

theorem approx [DecidableEq R]
    (L : ρ → R → E) (Q : (E →+* ℂ) → Matrix R R ℂ) (b : ρ → ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hc : ∀ σ i j, Q (ComplexEmbedding.conjugate σ) i j = conj (Q σ i j))
    (hq : ∀ σ, IsUnit (Q σ).det)
    (hf : ∀ (σ : E →+* ℂ) (y : R → ℂ), ∑ i, ‖∑ k, σ (L i k)*y k‖^2 ≤
      Λ^2 * ∑ k, ‖∑ j, Q σ k j * y j‖^2) :
    ∃ H : ℝ, ∃ a : ρ → 𝓞 E, ∃ A : Matrix R R (𝓞 E),
      (∀ i, a i ≠ 0) ∧
      (∀ i k, IsIntegral ℤ ((a i:E)*L i k)) ∧
      (∀ (σ : E →+* ℂ) i, |log ‖σ (a i:E)‖ - (H + b i - log Λ)| ≤ 1) ∧
      ∀ (σ : E →+* ℂ) (y : R → ℂ),
        exp (-2) * (∑ k, ‖∑ j, Q σ k j * y j‖^2) ≤ exp (-2*H) *
          (2 * (∑ j, ‖y j‖^2) + (∑ k, ‖∑ j, σ (A k j:E) * y j‖^2) +
            ∑ i, exp (-2 * b i) * ‖∑ k, σ ((a i:E)*L i k)*y k‖^2) ∧
        exp (-2*H) * (2 * (∑ j, ‖y j‖^2) + (∑ k, ‖∑ j, σ (A k j:E) * y j‖^2) +
            ∑ i, exp (-2 * b i) * ‖∑ k, σ ((a i:E)*L i k)*y k‖^2) ≤
          exp 2 * (∑ k, ‖∑ j, Q σ k j * y j‖^2) := by
  obtain ⟨T,ht,⟨A,hA⟩,⟨a,ha,hL,h⟩⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((approximate Q hc hq).and
      (multiples L (fun i => exp (b i) / Λ) (fun i => by positivity)))).exists
  refine ⟨log T,a,A,ha,hL,fun σ i => log_range ht hΛ (h σ i),fun σ y => ?_⟩
  exact normalize ht (quad_nonneg _) (hA σ y) (by positivity)
    (marked_bound L b σ a y hΛ (fun i => (h σ i).2) (hf σ y))

#print axioms approx
end ErdosWoods.Comparison.Orders.Metric
