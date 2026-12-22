import SelectedCascadeTransduce
/-! The polynomial signal recurrence at unit correction is exact. -/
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

variable (v x : Point D N → ℂ)

theorem direct (i : Point D N) (e : Hop D N) (j) :
    (g.unitKit v).line B v 1 i e j =
      matC g.U i (src e) * (g.unitKit v).mask B v (B.age i) e * matC g.L (dst e) j := by
  unfold Kit.line
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      have hu : (g.U (src e) (src e) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (g.posU _).ne'
      have hl : (g.L (dst e) (dst e) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (g.posL _).ne'
      simp only [Kit.mask,ite_true,Kit.wire,unitKit,factor,Complex.ofReal_mul,matC_apply]
      field_simp
  rw [one_mul]
  rfl

abbrev trace := Aged.signal B.age g.A (g.line v) (g.A.enter x)

theorem advance (z : Point D N → ℂ) (i) :
    (g.unitKit v).advance B v 1 x (star x) z i =
      x i + (matC g.U *ᵥ g.cell v (B.age i) *ᵥ
        (matC g.L *ᵥ z + Aged.echo B.age g.A (g.line v) (g.A.enter x) z (B.age i))) i := by
  rw [Kit.advance,g.left]
  simp only [g.direct,one_mul,g.reflected,Pi.add_apply,mul_add,sum_add_distrib]
  congr 2
  exact sum_congr rfl fun e _ => by simp only [mulVec,dotProduct,mul_sum,←mul_assoc]

theorem signal {r : ℝ} (h : Damping (g.line v) r) :
    (g.unitKit v).signal B v 1 x (star x) = g.trace v x := by
  apply Kit.fixed_unique (g.sparse v h).ordered
  funext i
  rw [g.advance]
  exact (g.ordered _).recurrence h _ _

#print axioms signal
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
