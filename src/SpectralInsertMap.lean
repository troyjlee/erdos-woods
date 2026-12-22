import SpectralInsertBlock

/-!
# Embedding a main matrix leaves all inserted scalar rows fixed
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] (e : R ≃ I ⊕ J)
  [DecidableEq J]

omit [Fintype I] [Fintype J] [Fintype R] in
theorem insertBlock_map {K L : Type} [CommRing K] [CommRing L] (A : Matrix I I K)
    (f : K →+* L) :
    (insertBlock e A).map f = insertBlock e (A.map f) := by
  ext a b
  obtain ⟨i|i,rfl⟩ := e.symm.surjective a <;>
    obtain ⟨j|j,rfl⟩ := e.symm.surjective b <;>
    simp [insertBlock,Matrix.submatrix_apply,Matrix.one_apply]

theorem insertBlock_null [DecidableEq I] (A : Matrix I I ℂ) (hu : IsUnit A.det)
    {z : R → ℂ} :
    (∀ i : I, insertBlock e A (e.symm (.inl i)) ⬝ᵥ z = 0) ↔
    (∀ i : I, z (e.symm (.inl i)) = 0) := by
  simp only [insertBlock_left]
  let y (i : I) := z (e.symm (.inl i))
  constructor
  · intro h
    have he : A.mulVec y = 0 := funext h
    have hx : y = 0 := by
      rw [← one_mulVec y,← nonsing_inv_mul _ hu,← mulVec_mulVec,he,mulVec_zero]
    exact fun i => congrFun hx i
  · intro h i
    simp [dotProduct,h]

#print axioms insertBlock_null

end ErdosWoods.Comparison.Orders.Metric
