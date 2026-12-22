import OAI.NumberTheory.Beal.Sensor.Regions
import SelectedCascadeSockets
/-! Active columns of a grid with an integral grading and endpoint order. -/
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

open Sensor Profile
structure Board (D : Type) where
  base : D → Band
  time : D → ℝ
  label : D → Sector

namespace Board
variable (B : Board D)

def freq (i : Point D N) := bandAt (B.base i.1) i.2.val
def age (i : Point D N) := B.time i.1 - i.2.val
def tag (i : Point D N) := B.label i.1
def tail (i : Point D N) := i.2 = Fin.last N

omit [Fintype D] in
@[simp] theorem age_root (d : D) : B.age (root (N:=N) d) = B.time d := by simp [age,root]

omit [Fintype D] in
theorem des (e : Hop D N) : B.age (src e) = B.age (dst e) + 1 := by
  simp [age,src,dst]
  ring

omit [Fintype D] in
theorem across (e : Hop D N) : (B.freq (dst e)).lo = (B.freq (src e)).hi :=
  lo_succ _ _

omit [Fintype D] in
theorem here (a : Hop D N → ℂ) : Along B.tag (move a) := by
  intro i j
  cases i using tip_cases with
  | ht d => simp
  | hs e =>
    rw [move_src]
    split
    · next h => subst j; exact fun _ => rfl
    simp

def integral (N : ℕ) : Prop :=
  ∀ i j : Point D N, B.age i < B.age j → B.age i + 1 ≤ B.age j

end Board

variable {B : Board D}

/-- A direct sum of gauge matrices. Only one page time, sector, and type
    (internal or terminal) are mixed in any one block. -/
structure Sheet (B : Board D) (N : ℕ) extends Gauge (B.freq (N:=N)) where
  timed : Graded B.age (setup toGauge)
  based : Graded B.tag (setup toGauge)
  closed : Graded Board.tail (setup toGauge)
  gap : B.integral N

namespace Sheet
variable (g : Sheet B N)

abbrev A := setup g.toGauge

theorem ordered (a : Hop D N → ℂ) : Aged B.age g.A (move a) := by
  refine ⟨g.timed,?_,g.gap⟩
  intro i j
  cases i using tip_cases with
  | ht d => simp
  | hs e =>
    rw [move_src]
    split
    · next h => subst j; exact fun _ => B.des e
    simp

end Sheet
#print axioms Sheet.ordered
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
