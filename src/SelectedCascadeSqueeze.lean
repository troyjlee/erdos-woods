import SelectedCascadeResponseMap
/-! The solution remains in the open symmetric unit ball. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

namespace Gate
variable (G : Gate D) {Z : Matrix D D ℂ}

theorem detT : IsUnit G.Tᵀ.det := by rw [det_transpose]; exact G.det

theorem strict_sigma (h : Strict Z) : Strict (G.sigma Z) := by
  intro x hx
  let t := G.back Z *ᵥ Z *ᵥ G.Tᵀ *ᵥ x
  let r := G.Tᵀ *ᵥ x - G.C *ᵥ t
  have ht : t = Z *ᵥ r := by
    unfold r
    rw [mulVec_sub]
    exact eq_sub_of_add_eq (G.solve h (Z *ᵥ G.Tᵀ *ᵥ x))
  have hr : r ≠ 0 := by
    intro hr
    rw [hr,mulVec_zero] at ht
    unfold r at hr
    rw [ht,mulVec_zero,sub_zero] at hr
    exact hx (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr G.detT)
      (hr.trans (mulVec_zero _).symm))

  have hm : size t < size r := ht.symm ▸ h _ hr
  have hs : size (G.T *ᵥ t + G.F *ᵥ x) + size r = size t + size x := G.scatter t x
  rw [G.sigma_apply]
  change size (G.T *ᵥ t + G.F *ᵥ x) < size x
  linarith only [hs,hm]

def move (u : D → ℂ) := G.Tᵀ⁻¹ *ᵥ (u - G.C *ᵥ star u)

theorem move_eq (u) : G.Tᵀ *ᵥ G.move u = u - G.C *ᵥ star u := by
  rw [move,mulVec_mulVec,mul_nonsing_inv _ G.detT,one_mulVec]

theorem move_conj (u) : G.Tᵀ *ᵥ star (G.move u) = star u - G.C *ᵥ u := by
  have h := congrArg star (G.move_eq u)
  rw [star_mulVec,G.adjT,← mulVec_transpose,star_sub,star_mulVec,G.realC,star_star,
    ← mulVec_transpose,G.symm] at h
  exact h

#print axioms strict_sigma
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
