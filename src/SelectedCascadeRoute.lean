import SelectedCascadeRoot
/-! Feedback, inverse and initial matrices preserve all sector decompositions. -/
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

theorem matC_inv {M : Matrix D D ℝ} (h : IsUnit M) : matC M⁻¹ = (matC M)⁻¹ := by
  have hR := (isUnit_iff_isUnit_det _).mp h
  have hC := (isUnit_iff_isUnit_det _).mp (h.map matC)
  rw [← one_mul ((matC M)⁻¹),← map_one matC,← nonsing_inv_mul _ hR,
    map_mul,Matrix.mul_assoc,mul_nonsing_inv _ hC,mul_one]

theorem Along.pull {I : Type} {v : D → I} {M : Matrix D D ℂ}
    [h : DecidableEq D] (ha : Along v M) (hu : IsUnit M.det) : Along v M⁻¹ := by
  obtain rfl := Subsingleton.elim h (fun a b => Classical.propDecidable (a = b))
  exact ha.inv hu

namespace Graded
open Gate
variable {I : Type} {v : D → I} {A : Setup D} {R : Matrix D D ℂ}

theorem feedback (g : Graded v A) (h : Along v R) {r : ℝ} (d : Damping R r) :
    Along v (A.gate.feedback R) := by
  let f := Sum.elim v v
  have hl : Along f (A.gate.wrap R) := by
    rintro (i|i) (j|j)
    · exact (g.T.mul h) i j
    · exact (g.F.mul h.trans) i j
    · intro hz
      exact (g.C.mul h) i j (neg_ne_zero.mp hz)
    exact (g.T.trans.mul h.trans) i j
  have hh : Along f (1 - A.gate.wrap R) := by
    intro i j hij
    by_cases he : i = j
    · rw [he]
    simp only [Matrix.sub_apply,one_apply_ne he,zero_sub,neg_ne_zero] at hij
    exact hl i j hij
  have hi := hh.pull (A.gate.admissible d)
  intro i j h'
  simp only [Gate.feedback,inspect,mul_apply] at h'
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h'
  have hm : v i = f k := hi (.inl i) k (mul_ne_zero_iff.mp hk).1
  refine hm.trans ?_
  have hv := (mul_ne_zero_iff.mp hk).2
  cases k with
  | inl k => exact g.F k j hv
  | inr k => exact g.T.trans k j hv

end Graded

namespace Trail.Sheet
variable {N : ℕ} {B : Board D} (g : Sheet B N)

theorem inv_initial {I : Type} {v : Point D N → I} (h : Graded v g.A) :
    Along (fun i => v (root i)) (matC g.first⁻¹) := by
  have he := (isUnit_iff_isUnit_det _).mpr g.baseUnit
  rw [matC_inv he]
  exact Along.inv (fun i j => h.lower (root i) (root j))
    ((isUnit_iff_isUnit_det _).mp (he.map matC))

theorem reflects (x) : g.A.enter (star x) = star (g.A.enter x) := by
  rw [Setup.enter,Setup.enter,← matC_inv g.A.isoU]
  funext i
  simp [mulVec,dotProduct,matC_apply,star_sum]

end Trail.Sheet
#print axioms Graded.feedback
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
