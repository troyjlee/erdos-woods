import SelectedCascadeGate
/-! Energy conservation in the two ports and strict contractivity. -/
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

theorem adj (A : Matrix D D ℂ) (x y : D → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [star_mulVec,dotProduct_mulVec]

namespace Gate
variable (G : Gate D)

theorem schur_apply (x) :
    G.Tᵀ *ᵥ G.T *ᵥ x + G.C *ᵥ G.C *ᵥ x = x := by
  rw [mulVec_mulVec,mulVec_mulVec,← add_mulVec,G.schur,one_mulVec]

theorem flip_apply (x) :
    G.T *ᵥ G.Tᵀ *ᵥ x + G.F *ᵥ G.F *ᵥ x = x := by
  rw [mulVec_mulVec,mulVec_mulVec,← add_mulVec,G.flip_schur,one_mulVec]

theorem norm (x : D → ℂ) :
    size (G.T *ᵥ x) + size (G.C *ᵥ x) = size x := by
  rw [size,size,size,adj,adj,G.realT,G.realC,← Complex.add_re,← dotProduct_add,G.schur_apply]

theorem adjT : G.Tᵀᴴ = G.T := by rw [← G.realT,conjTranspose_conjTranspose]

theorem norm' (y : D → ℂ) :
    size (G.Tᵀ *ᵥ y) + size (G.F *ᵥ y) = size y := by
  rw [size,size,size,adj,adj,G.adjT,G.F_real,← Complex.add_re,← dotProduct_add,G.flip_apply]

theorem scatter (x y : D → ℂ) :
    size (G.T *ᵥ x + G.F *ᵥ y) + size (G.Tᵀ *ᵥ y - G.C *ᵥ x) = size x + size y := by
  have h : (star (G.T *ᵥ x) ⬝ᵥ G.F *ᵥ y).re = (star (G.Tᵀ *ᵥ y) ⬝ᵥ G.C *ᵥ x).re := by
    rw [flip (G.Tᵀ *ᵥ y),adj,adj,G.realT,G.realC,mulVec_mulVec,mulVec_mulVec,G.right]
  have ha (u v : D → ℂ) :
      size (u + v) = size u + size v + 2 * (star u ⬝ᵥ v).re := by
    simp only [size,star_add,add_dotProduct,dotProduct_add,Complex.add_re]
    linarith [flip u v]
  have hs (u v : D → ℂ) :
      size (u - v) = size u + size v - 2 * (star u ⬝ᵥ v).re := by
    simp only [size,star_sub,sub_dotProduct,dotProduct_sub,Complex.sub_re]
    linarith [flip u v]
  rw [ha,hs,h]
  linarith only [G.norm x,G.norm' y]

theorem strict : Strict G.C := by
  intro x hx
  have hn : G.T *ᵥ x ≠ 0 := fun h =>
    hx (mulVec_injective_iff_isUnit.mpr G.iso (h.trans (mulVec_zero _).symm))
  have ht : 0 < size (G.T *ᵥ x) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [size_eq]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  linarith only [ht,G.norm x]

#print axioms scatter
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
