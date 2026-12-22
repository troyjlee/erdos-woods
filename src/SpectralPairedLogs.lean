import SpectralRowNorm

/-!
# Bound the nonconstant rows of the completed reverse prediction
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Paired
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (U : Matrix R R (𝓞 K)) (S : R → ℝ) (h : R → ℝ) (H : ℝ)

omit [NumberField K] in
theorem det_for (d : DecidableEq (R ⊕ R)) : @Matrix.det _ d _ _ _ (extend U) = 1 := by
  rw [Subsingleton.elim d (fun a b => instDecidableEqSum a b)]
  exact determinant U

def logs (i : R ⊕ R) (σ : K →+* ℂ) :=
  gs (weighted (extend U) (scales S) σ) prior i

omit [NumberField K] in
theorem conserve (hs : ∀ i, 0 < S i) (σ : K →+* ℂ) :
    ∑ i, logs U S i σ = ∑ i, log (S i) := by
  let := order R
  refine (weighted_sum (extend U) (scales S) σ (det_for U _) (scales_pos S hs)).trans ?_
  simp [Fintype.sum_sum_type,scales]

omit [NumberField K] in
theorem first (hs : ∀ i, 0 < S i) (σ : K →+* ℂ) (i : R)
    {d : ℝ} (hd : (∑ k, ‖σ (U i k:K)‖^2 * (S k)^2) + 1 ≤ exp (2*d)) :
    logs U S (Sum.inl i) σ ≤ d := by
  let := order R
  refine weighted_le_row (extend U) (scales S) σ (det_for U _) (scales_pos S hs) (Sum.inl i) ?_
  rw [Fintype.sum_sum_type,add_comm]
  simpa [extend,scales,one_apply,apply_ite] using hd

variable {M : Matrix R R (𝓞 K)} {A : Type} {q : A → R → ℕ}
  {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {S h H} {ε G : ℝ} {Q : R → ℕ}
  (D : Opposite M S q f B h H ε G Q)

omit [NumberField K] in
theorem forecast (hs : ∀ i, 0 < S i) (σ : K →+* ℂ) (i : R) :
    logs (D.T*M) S (Sum.inl i) σ ≤ gs (weighted M S σ) earlier i + log (Q i) + ε :=
  first _ _ hs _ _ (D.forecast σ i)

#print axioms conserve
#print axioms forecast

end ErdosWoods.Comparison.Orders.Metric.Paired
