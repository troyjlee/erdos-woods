import SelectedCascadeSparsity
import SelectedCascadeRoute
/-! Install the simultaneous analytic responses in the finite program. -/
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

def Setup.backward (A : Setup D) := (matC A.U)⁻¹

theorem Setup.backward_real (A : Setup D) : A.backward = matC A.U⁻¹ :=
  (matC_inv A.isoU).symm

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

def factor (e : Hop D N) := g.U (src e) (src e) * g.L (dst e) (dst e)
def lead (d : D) := g.L (root d) (root d)

theorem factor_pos (e) : 0 < g.factor e := mul_pos (g.posU _) (g.posL _)
theorem lead_pos (d) : 0 < g.lead d := g.posL _

variable (v : Point D N → ℂ)

def leg (e : Hop D N) := (g.factor e : ℂ)⁻¹ * v (dst e)
def line := move (g.leg v)

def unitKit : Kit D N ℂ where
  low := matC g.L
  up := matC g.U
  turn := g.A.gate.C
  back := g.A.backward
  fore := g.A.gate.C * g.A.backward
  first := matC g.first⁻¹
  scale e := (g.factor e : ℂ)⁻¹
  front d := (g.lead d : ℂ)⁻¹
  echo t := g.A.gate.feedback (Aged.upto B.age (g.line v) t)
  all := g.A.gate.feedback (g.line v)

theorem route {R : Matrix (Point D N) (Point D N) ℂ}
    (hr : ∀ {I : Type} (a : Point D N → I), Graded a g.A → Along a R) :
    ∀ i j, R i j ≠ 0 → B.Colocated i j :=
  fun _ _ h => ⟨hr _ g.based _ _ h,hr _ g.timed _ _ h,
    iff_of_eq (hr _ g.closed _ _ h)⟩

theorem sparse {r : ℝ} (h : Damping (g.line v) r) : (g.unitKit v).Sparse B := by
  constructor
  · exact fun i j e => ⟨g.route (R:=matC g.U) (fun _ ha => ha.upper) i j e,
      g.triangularU i j (fun hz => e (by simp [unitKit,matC_apply,hz]))⟩
  · exact fun i j e => ⟨g.route (R:=matC g.L) (fun _ ha => ha.lower) i j e,
      g.triangularL i j (fun hz => e (by simp [unitKit,matC_apply,hz]))⟩
  · exact g.route fun _ ha => ha.back
  · exact g.route fun _ ha => ha.C.mul ha.back
  · exact g.route fun _ ha => ha.C
  · intro d e he
    refine ⟨g.inv_initial g.based d e he,?_,?_⟩
    · simpa only [Board.age_root] using g.inv_initial g.timed d e he
    · rcases g.backward d e (fun h => he (by simp [unitKit,matC_apply,h])) with h|h
      · rw [h]
      exact h.le
  intro t
  exact g.based.feedback (fun i j e => B.here _ i j (cut_ne e).2)
    (cut_damp h _)

#print axioms sparse
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
