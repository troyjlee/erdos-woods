import SpectralGraphRange

/-!
# A unit logarithmic allowance for the prescribed output metric
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {ρ R : Type} [Fintype ρ] [Fintype R] {E : Type} [Field E] [NumberField E]
  {L : ρ → R → E} {Q : (E →+* ℂ) → Matrix R R ℂ} {b : ρ → ℝ} {Λ : ℝ}
  (Z : Realization L Q b Λ) (A : Matrix R R (𝓞 E)) (σ : E →+* ℂ)
variable {p : Augment ρ R ⊕ R → Finset (Augment ρ R ⊕ R)} {q : R → Finset R} {j : R}
  {U : Matrix R R ℂ}

theorem graph_allowance {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hb : y ≤ exp (H+1) * x ∧ x ≤ exp (1-H) * y) :
    |log x + H - log y| ≤ 1 := by
  have h : 0 < x := lt_of_le_of_ne hx (by
    intro hz
    rw [←hz,mul_zero] at hb
    exact (not_lt_of_ge hb.1) hy)
  have hl := log_le_log hy hb.1
  have hu := log_le_log h hb.2
  rw [log_mul (exp_pos _).ne' h.ne',log_exp] at hl
  rw [log_mul (exp_pos _).ne' hy.ne',log_exp] at hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [DecidableEq (Augment ρ R)] [DecidableEq R]

def predictionMatrix :=
  weighted (stack Z.Y A) (scales (balance b)) σ

omit [NumberField E] in
theorem Realization.prediction_error (h : After p q j)
    (hQ : IsUnit (Q σ).det) (hu : U * Q σ = mapped A σ)
    (hpos : 0 < ‖perp U q j‖) :
    |gs (predictionMatrix Z A σ) p (.inr j) + Z.H - gs U q j| ≤ 1 := by
  apply graph_allowance (norm_nonneg _) hpos
  refine after_range Z.Y (balance b) A σ h hQ hu (fun z => ?_)
  rw [onGraph_quad]
  exact root_range (quad_nonneg _) (by unfold quad; positivity) (Z.approx σ z)

#print axioms Realization.prediction_error

end ErdosWoods.Comparison.Orders.Metric
