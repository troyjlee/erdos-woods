import SpectralMixedBasis

/-!
# The mixed rows have no positive-depth pivot charges
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Mixed
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 K)) (S : R → ℝ) (D : ℝ) (h : R → ℝ) (H : ℝ)

omit [NumberField K] in
theorem witness (hm : M.det = 1) (p : Nat.Primes) (q : R → ℕ) :
    Tensor.Witness p (extend M) prior (source q) (target q) := by
  rintro (i|i) hi
  · exact False.elim (lt_irrefl 0 hi)
  let c : R ⊕ R → 𝓞 K := Sum.elim (M⁻¹ i) (fun _ => 0)
  have hi' (k : R) : ∑ j, M⁻¹ i j * M j k = if i = k then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (by rw [hm]; exact isUnit_one),Matrix.one_apply]
  refine ⟨c,1,one_ne_zero,?_,?_,?_⟩
  · simpa using (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt)
  · rintro (j|j) hj
    · exact False.elim (hj ((mem_prior ..).mpr (Sum.Lex.inl_lt_inr j i)))
    · rfl
  · rintro (k|k) hk
    · have hn : i ≠ k := by
        intro he
        subst k
        exact lt_irrefl _ hk
      simp [Fintype.sum_sum_type,c,extend,hi',hn]
    · simp [Fintype.sum_sum_type,c,extend,hi',Matrix.one_apply]

omit [LinearOrder R] [Fintype R] in
theorem matched (q : R → ℕ) :
    ∃ e : R ⊕ R ≃ R ⊕ R, ∀ i, target q i = source q (e i) := by
  exact ⟨Equiv.sumComm _ _,Sum.rec (fun _ => rfl) (fun _ => rfl)⟩

#print axioms witness

end ErdosWoods.Comparison.Orders.Metric.Mixed
