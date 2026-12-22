import SelectedCascadeRecover
/-! Remove all first-position couplings before retaining later echoes. -/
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

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

variable (v x : Point D N → ℂ) {r : ℝ} (h : Damping (g.line v) r)
include h

theorem rows (d : D) :
    (matC g.first *ᵥ (g.unitKit v).row B v 1 x (star x) (g.trace v x)) d =
      g.A.gate.main (g.line v) (g.A.enter x) (root d) := by
  let z := g.trace v x
  let k := g.unitKit v
  have he : k.row B v 1 x (star x) z =
      (z ∘ root) + matC g.first⁻¹ *ᵥ k.plus B v x (star x) z := by
    funext e
    simp [Kit.row,k,unitKit]
  have ho : Aged B.age g.A (g.line v) := g.ordered _
  rw [he,mulVec_add,mulVec_mulVec,g.compose,one_mulVec,
    ho.frozen h,Board.age_root,Pi.add_apply]
  rw [Kit.plus]
  change (_ + (_ + _)) = (∑ i, matC g.L (root d) i * z i) + _
  rw [split_in,add_assoc]
  simp only [k,g.reflected]
  rfl

omit h in
theorem top (d e : D) :
    (g.unitKit v).top 1 d e = (g.lead d : ℂ)⁻¹ * matC g.first d e := by
  by_cases hd : d = e
  · subst e
    simp only [Kit.top,↓reduceIte]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (g.lead_pos d).ne')).symm
  simp only [Kit.top,hd,↓reduceIte,one_mul]
  rfl

theorem output (d : D) :
    (g.unitKit v).output B v 1 x (star x) d =
      v (root d) * ((g.lead d : ℂ)⁻¹ * g.A.gate.main (g.line v) (g.A.enter x) (root d)) := by
  rw [Kit.output,g.signal v x h,Kit.reading,← g.rows v x h]
  simp only [g.top,mulVec,dotProduct,mul_sum,←mul_assoc]

#print axioms output
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
