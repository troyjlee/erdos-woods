import SelectedCascadeQuadratic
/-! The scattering equations on an arbitrary directed wiring of the slots. -/
set_option autoImplicit false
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
variable (G : Gate D)

structure Runs (R : Matrix D D ℂ) (h b w l : D → ℂ) : Prop where
  head : w = G.T *ᵥ (h + R *ᵥ w) + G.F *ᵥ (b + Rᵀ *ᵥ l)
  rear : l = star h + (G.Tᵀ *ᵥ (b + Rᵀ *ᵥ l) - G.C *ᵥ (h + R *ᵥ w))

variable {G} {R : Matrix D D ℂ} {h b w l : D → ℂ}

theorem Runs.flux (s : G.Runs R h b w l) :
    size w + size l - size (R *ᵥ w) - size (b + Rᵀ *ᵥ l) =
      2 * (star h ⬝ᵥ R *ᵥ w + h ⬝ᵥ l).re := by
  have hs := G.scatter (h + R *ᵥ w) (b + Rᵀ *ᵥ l)
  have hfront := s.head
  have hback := (sub_eq_iff_eq_add'.mpr s.rear)
  rw [← hfront,← hback] at hs
  have ha (x y : D → ℂ) : size (x + y) = size x + size y + 2 * (star x ⬝ᵥ y).re := by
    simp only [size,star_add,add_dotProduct,dotProduct_add,Complex.add_re]
    linarith only [flip x y]

  have hb : size (l - star h) = size l + size h - 2 * (h ⬝ᵥ l).re := by
    have hh := flip (star h) l
    rw [star_star] at hh
    simp only [size,star_sub,star_star,sub_dotProduct,dotProduct_sub,Complex.sub_re]
    rw [dotProduct_comm h (star h)]
    linarith only [hh]
  rw [hb,ha h] at hs
  rw [Complex.add_re]
  linarith only [hs]

variable (G)
theorem pairing (p t q u : D → ℂ) :
    (G.T *ᵥ p + G.F *ᵥ t) ⬝ᵥ u - t ⬝ᵥ (G.T *ᵥ q + G.F *ᵥ u) =
      p ⬝ᵥ (G.Tᵀ *ᵥ u - G.C *ᵥ q) - (G.Tᵀ *ᵥ t - G.C *ᵥ p) ⬝ᵥ q := by
  have hf : G.F *ᵥ t ⬝ᵥ u = t ⬝ᵥ G.F *ᵥ u := by
    rw [dotProduct_mulVec,← mulVec_transpose,G.F_symm]
  have hc : G.C *ᵥ p ⬝ᵥ q = p ⬝ᵥ G.C *ᵥ q := by
    rw [dotProduct_mulVec,← mulVec_transpose,G.symm]
  rw [add_dotProduct,dotProduct_add,dotProduct_sub,sub_dotProduct,hf,hc,
    dotProduct_transpose_mulVec,dotProduct_comm (G.T *ᵥ p),
    dotProduct_mulVec t G.T,← mulVec_transpose]
  abel

#print axioms pairing
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
