import SpectralPairedBasis

/-!
# The completed reverse basis has the unchanged pivot counts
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
theorem invertible : (extend U)⁻¹ * extend U = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [determinant];exact isUnit_one)

theorem witness (p : Nat.Primes) (q : R → ℕ) :
    Tensor.Witness p (extend U) prior (credits q) (credits q) := by
  rintro (i|i) hi
  · exact False.elim (lt_irrefl 0 hi)
  refine ⟨0,1,one_ne_zero,?_,fun _ _ => rfl,?_⟩
  · simpa using (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt)
  · rintro (k|k) hk
    · simp [extend]
    · have hn : i ≠ k := by
        intro he
        subst k
        exact lt_irrefl _ hk
      simp [extend,one_apply,hn]

theorem mem_prior (i k : R ⊕ R) : k ∈ prior i ↔ key k < key i := by
  let := order R
  exact mem_earlier

theorem monotone (hs : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
    (i k : R ⊕ R) (hk : k ∈ prior i) : depth h H i ≤ depth h H k :=
  sorted h H hs hr k i ((mem_prior ..).mp hk).le

omit [NumberField K] in
theorem predicted (hs : ∀ i, 0 < S i) :
    Predicted (extend U) prior (fun i => log (scales S i))
      (fun i σ => gs (weighted (extend U) (scales S) σ) prior i) := by
  intro i σ
  simp only [exp_log (scales_pos S hs _)]
  exact prediction _ _ _ prior i

#print axioms witness
#print axioms predicted

end ErdosWoods.Comparison.Orders.Metric.Paired
