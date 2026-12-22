import SpectralBlockPivot
import SpectralInsertMap

/-!
# When the main block is earlier it contributes its full span
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] (e : R ≃ I ⊕ J)
  [DecidableEq J]

variable [DecidableEq I] {A B : Matrix I I ℂ} {S : Finset R}

theorem earlier_null (ha : IsUnit A.det) (hb : IsUnit B.det)
    (hs : ∀ i k : I, e.symm (.inl i) ∈ S → e.symm (.inl k) ∈ S)
    (z : R → ℂ) (h : ∀ c ∈ S, insertBlock e A c ⬝ᵥ z = 0) :
    ∀ c ∈ S, insertBlock e B c ⬝ᵥ z = 0 := by
  intro c
  obtain ⟨i|i,rfl⟩ := e.symm.surjective c
  · intro hi
    exact (insertBlock_null e B hb).mpr
      ((insertBlock_null e A ha).mp fun k => h _ (hs i k hi)) i
  intro hi
  rw [insertBlock_right,← insertBlock_right e A i z]
  exact h _ hi

theorem earlier_equiv (ha : IsUnit A.det) (hb : IsUnit B.det)
    (hs : ∀ i k : I, e.symm (.inl i) ∈ S → e.symm (.inl k) ∈ S)
    (z : R → ℂ) :
    (∀ c ∈ S, insertBlock e A c ⬝ᵥ z = 0) ↔ (∀ c ∈ S, insertBlock e B c ⬝ᵥ z = 0) :=
  ⟨earlier_null e ha hb hs z,earlier_null e hb ha hs z⟩

#print axioms earlier_equiv

end ErdosWoods.Comparison.Orders.Metric
