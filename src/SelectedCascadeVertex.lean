import SelectedCascadeSqueeze
/-! Passing a witness to the new linear system without an implicit
    choice of critical point. -/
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

structure Vertex (Z : Matrix D D ℂ) (w v : D → ℂ) : Prop where
  small : Strict Z
  symm : Zᵀ = Z
  witness : w = v + Z *ᵥ star v

namespace Gate
variable (G : Gate D) {Z : Matrix D D ℂ} {w v : D → ℂ}

def emit (Z) (w) := G.T *ᵥ G.back Z *ᵥ w

theorem move_swap (v) : G.T *ᵥ v = G.move v + G.F *ᵥ star (G.move v) := by
  apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr G.detT)
  rw [mulVec_add,G.move_eq,mulVec_mulVec _ _ G.F,G.right,
    ← mulVec_mulVec,G.move_conj,mulVec_sub]
  exact (eq_sub_of_add_eq (G.schur_apply v)).trans (by abel)

theorem carries (h : Vertex Z w v) : Vertex (G.sigma Z) (G.emit Z w) (G.move v) := by
  refine ⟨G.strict_sigma h.small,G.sigma_symm h.small h.symm,?_⟩
  have hy : w - Z *ᵥ G.Tᵀ *ᵥ star (G.move v) = v + Z *ᵥ G.C *ᵥ v := by
    rw [h.witness,G.move_conj,mulVec_sub]
    abel

  have hi := G.undo h.small v
  rw [← hy,mulVec_sub] at hi
  have ht := congrArg (G.T *ᵥ ·) hi
  rw [mulVec_sub,G.move_swap v] at ht
  rw [emit,G.sigma_apply,sub_eq_iff_eq_add.mp ht]
  abel

def charge (Z) (w) := w ⬝ᵥ (G.C *ᵥ G.back Z *ᵥ w)

theorem account (h : Vertex Z w v) :
    star v ⬝ᵥ w - star (G.move v) ⬝ᵥ G.emit Z w = G.charge Z w := by
  let u := G.back Z *ᵥ w
  have hf : star v ⬝ᵥ w = star v ⬝ᵥ u + Z *ᵥ star v ⬝ᵥ G.C *ᵥ u := by
    have he : w = u + Z *ᵥ G.C *ᵥ u := (G.solve h.small _).symm
    conv_lhs => rw [he,dotProduct_add]
    rw [dotProduct_mulVec _ Z,← mulVec_transpose,h.symm]
  rw [emit,dotProduct_mulVec,← mulVec_transpose,G.move_conj,sub_dotProduct,hf,charge]
  rw [show G.back Z *ᵥ w = u from rfl]
  conv_rhs => rw [h.witness,add_dotProduct,dotProduct_mulVec v,← mulVec_transpose,G.symm]
  abel

#print axioms account
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
