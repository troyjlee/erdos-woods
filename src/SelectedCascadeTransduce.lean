import SelectedCascadeLoad
/-! Open the edge sums and identify the two transposed multiplications. -/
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

variable (v x : Point D N → ℂ) (t : ℝ)

abbrev cell := Aged.cell B.age (g.line v) t

theorem current (i : Point D N) (j : Point D N) :
    g.cell v t i j = move ((g.unitKit v).mask B v t) i j := by
  cases i using tip_cases with
  | ht d => simp [cell,Aged.cell,cut,line]
  | hs e =>
    simp only [cell,Aged.cell,cut,of_apply,line,move_src]
    by_cases h : dst e = j
    · simp only [h,ite_true]
      rfl
    simp [h]

theorem left (M : Matrix (Point D N) (Point D N) ℂ) (z : Point D N → ℂ) (i) :
    (M *ᵥ g.cell v t *ᵥ z) i =
      ∑ e, M i (src e) * (g.unitKit v).mask B v t e * z (dst e) := by
  rw [show g.cell v t = _ from Matrix.ext (g.current v t)]
  change ∑ j, M i j * _ = _
  rw [split_out]
  simp [move_apply,mul_assoc]

theorem right (M : Matrix (Point D N) (Point D N) ℂ) (z : Point D N → ℂ) (i) :
    (M *ᵥ (g.cell v t)ᵀ *ᵥ z) i =
      ∑ e, M i (dst e) * (g.unitKit v).mask B v t e * z (src e) := by
  rw [show g.cell v t = _ from Matrix.ext (g.current v t)]
  change ∑ j, M i j * _ = _
  rw [split_in]
  simp [back_apply,mul_assoc]

theorem fed (z : Point D N → ℂ) (e : Hop D N) :
    (g.unitKit v).feed B v x (star x) z t e =
      (star (g.A.enter x) - g.A.gate.C *ᵥ
        (g.A.enter x + g.cell v t *ᵥ matC g.L *ᵥ z)) (src e) := by
  rw [Kit.feed,mulVec_add,Pi.sub_apply,Pi.add_apply,g.left v t,
    ← g.reflects x]
  change _ - ((g.A.gate.C * g.A.backward) *ᵥ x) _ - _ = _
  rw [← mulVec_mulVec,←sub_sub]
  rfl

theorem reflected (z : Point D N → ℂ) :
    (g.unitKit v).reflect B v x (star x) z t =
      Aged.echo B.age g.A (g.line v) (g.A.enter x) z t := by
  funext i
  unfold Aged.echo
  rw [g.right v t]
  refine sum_congr rfl fun e _ => ?_
  rw [g.fed]
  rfl

#print axioms reflected
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
