import SpectralGraphLog

/-!
# One square block and scalar rows under a common column permutation
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] (e : R ≃ I ⊕ J)
  [DecidableEq J]

section
variable {K : Type} [CommRing K] (A B : Matrix I I K)

def insertBlock : Matrix R R K := (Matrix.fromBlocks A 0 0 1).submatrix e e

theorem insertBlock_mul :
    insertBlock e A * insertBlock e B = insertBlock e (A*B) := by
  simp [insertBlock,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]

omit [Fintype I] [Fintype J] [Fintype R] in
theorem insertBlock_one [DecidableEq I] [DecidableEq R] :
    insertBlock e (1 : Matrix I I K) = 1 := by
  rw [insertBlock,Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]

theorem insertBlock_det [DecidableEq I] [DecidableEq R] :
    (insertBlock e A).det = A.det := by
  rw [insertBlock,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem insertBlock_left (i : I) (x : R → K) :
    insertBlock e A (e.symm (.inl i)) ⬝ᵥ x =
      A i ⬝ᵥ (fun k => x (e.symm (.inl k))) := by
  rw [dotProduct,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
  simp [insertBlock,dotProduct,Matrix.submatrix_apply]

theorem insertBlock_right (i : J) (x : R → K) :
    insertBlock e A (e.symm (.inr i)) ⬝ᵥ x = x (e.symm (.inr i)) := by
  rw [dotProduct,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
  simp [insertBlock,Matrix.submatrix_apply,Matrix.one_apply]

end

omit [DecidableEq J] in
theorem quad_split (x : R → ℂ) :
    quad x = quad (fun i => x (e.symm (.inl i))) + quad (fun j => x (e.symm (.inr j))) := by
  rw [quad,← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
  rfl

omit [DecidableEq J] in
theorem quad_left (x : R → ℂ) : √(quad (fun k => x (e.symm (.inl k)))) ≤ √(quad x) := by
  rw [quad_split e x]
  exact sqrt_le_sqrt (le_add_of_nonneg_right (quad_nonneg _))

#print axioms insertBlock_left

end ErdosWoods.Comparison.Orders.Metric
