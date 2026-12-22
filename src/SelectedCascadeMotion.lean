import SelectedCascadeVertex
/-! Translation and phase rotation for a Gaussian state. -/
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

def bill (w v : D → ℂ) := (star v ⬝ᵥ w).re

def translate (Z : Matrix D D ℂ) (w h : D → ℂ) :=
  w + h + Z *ᵥ star h

def increment (Z : Matrix D D ℂ) (w h : D → ℂ) :=
  star h ⬝ᵥ (w + w + h + Z *ᵥ star h)

namespace Vertex
variable {Z : Matrix D D ℂ} {w v : D → ℂ}

theorem blank : Vertex (0 : Matrix D D ℂ) 0 0 :=
  ⟨Strict.of_norm (by simp),transpose_zero,by simp⟩

theorem add (h : Vertex Z w v) (u : D → ℂ) :
    Vertex Z (translate Z w u) (v + u) := by
  refine ⟨h.small,h.symm,?_⟩
  rw [translate,h.witness,star_add,mulVec_add]
  abel

theorem difference (h : Vertex Z w v) (u : D → ℂ) :
    bill (translate Z w u) (v+u) = bill w v + (increment Z w u).re := by
  have hs : star v ⬝ᵥ Z *ᵥ star u = star u ⬝ᵥ Z *ᵥ star v := by
    simpa only [h.symm] using dotProduct_transpose_mulVec Z (star v) (star u)

  simp only [bill,translate,increment,h.witness,star_add,add_dotProduct,dotProduct_add,
    Complex.add_re, hs]
  linarith only [flip v u]

theorem squeeze (h : Vertex Z w v) (G : Gate D) :
    bill (G.emit Z w) (G.move v) = bill w v - (G.charge Z w).re := by
  rw [← G.account h, Complex.sub_re,bill,bill]
  ring

end Vertex

variable {ρ : D → ℂ}

theorem phase_size (h : ∀ i, ‖ρ i‖ = 1) (w : D → ℂ) :
    size (diagonal ρ *ᵥ w) = size w := by
  simp only [size_eq,mulVec_diagonal,norm_mul,h,one_mul]

theorem phase_star (h : ∀ i, ‖ρ i‖ = 1) (w : D → ℂ) :
    diagonal ρ *ᵥ star (diagonal ρ *ᵥ w) = star w := by
  funext i
  simp only [mulVec_diagonal,Pi.star_apply,Complex.star_def,map_mul,← mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

theorem phase_bill (h : ∀ i, ‖ρ i‖ = 1) (w v : D → ℂ) :
    bill (diagonal ρ *ᵥ w) (diagonal ρ *ᵥ v) = bill w v := by
  rw [bill,dotProduct_mulVec,← mulVec_transpose,diagonal_transpose,phase_star h,bill]

theorem Vertex.phase {Z : Matrix D D ℂ} {w v : D → ℂ} (g : Vertex Z w v)
    (h : ∀ i, ‖ρ i‖ = 1) : Vertex (diagonal ρ * Z * diagonal ρ)
      (diagonal ρ *ᵥ w) (diagonal ρ *ᵥ v) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hm : diagonal ρ *ᵥ x ≠ 0 := by
      intro he
      have hn := phase_star h x
      rw [he,star_zero,mulVec_zero] at hn
      exact hx (star_eq_zero.mp hn.symm)
    rw [← mulVec_mulVec,← mulVec_mulVec,phase_size h]
    exact (g.small _ hm).trans_eq (phase_size h x)
  · rw [transpose_mul,transpose_mul,diagonal_transpose,g.symm,Matrix.mul_assoc]
  · rw [← mulVec_mulVec,← mulVec_mulVec,phase_star h,g.witness,mulVec_add]

#print axioms Vertex.phase
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
