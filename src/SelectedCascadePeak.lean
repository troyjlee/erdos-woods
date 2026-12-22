import SelectedCascadeMotion
/-! Completing the square in arbitrary dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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

def test (w : D → ℂ) (Z : Matrix D D ℂ) (x : D → ℂ) : ℝ :=
  2 * (x ⬝ᵥ w).re - (x ⬝ᵥ Z *ᵥ x).re - size x

namespace Vertex
variable {Z : Matrix D D ℂ} {w v : D → ℂ}

theorem square (h : Vertex Z w v) (d : D → ℂ) :
    test w Z (d + star v) = bill w v - (size d + (d ⬝ᵥ Z *ᵥ d).re) := by
  have hs : star v ⬝ᵥ Z *ᵥ d = d ⬝ᵥ Z *ᵥ star v := by
    simpa only [h.symm] using dotProduct_transpose_mulVec Z (star v) d
  have he : (star d ⬝ᵥ star v).re = (d ⬝ᵥ v).re := by
    rw [flip,star_star,dotProduct_comm]
  simp only [test,size,bill,h.witness,mulVec_add,star_add,star_star,add_dotProduct,
    dotProduct_add,Complex.add_re,hs,he]
  rw [dotProduct_comm v (star v), dotProduct_comm v d]
  ring

theorem major (h : Vertex Z w v) (x : D → ℂ) : test w Z x ≤ bill w v := by
  have hh (d : D → ℂ) : 0 ≤ size d + (d ⬝ᵥ Z *ᵥ d).re := by
    have hd := size_neg_le (-d) (Z *ᵥ d)
    rw [neg_dotProduct,Complex.neg_re,show size (-d) = size d by simp [size_eq]] at hd
    linarith only [hd,h.small.bound d]
  rw [← sub_add_cancel x (star v),h.square]
  exact sub_le_self _ (hh _)

theorem free (h : Vertex Z w v) : 0 ≤ bill w v := by
  simpa [test] using h.major 0

theorem sharp (h : Vertex Z w v) : test w Z (star v) = bill w v := by
  simpa only [zero_add,size_zero,zero_dotProduct,Complex.zero_re,sub_zero] using h.square 0

end Vertex
#print axioms Vertex.major
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
