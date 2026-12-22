import SpectralAllLines

/-!
# Retaining either the minimum or the maximum in a scalar comparison

The common matrix is the same in both orientations up to an
output permutation. The unselected order is sent to a sink and
the retained order is available for further comparisons.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
  {q : X → I → ℕ} {r : X → J → ℕ} {s : X → K → ℕ} {t : X → H → ℕ}
variable {w : AbsoluteValue E ℝ} {d b : ℝ}
open Finset

namespace Comparator
variable (a b : X → ι → ℕ)

def kept (up : Bool) := if up then large a b else small a b
def leftOver (up : Bool) := if up then small a b else large a b

variable (E) in
def directed (up : Bool) : Move ((packets E a).pair (packets E b))
    ((packets E (kept a b up)).pair (packets E (leftOver a b up))) (side up) :=
  match up with
  | false => move E a b
  | true => (move E a b).rename (Scene.names_self _) (Scene.names_comm _ _) (by
      rintro (i|i) (j|j) h <;> simp [side] at h ⊢)

variable (E) in
theorem directed_unit (up : Bool) : (directed E a b up).UnitVolume := by
  cases up
  · exact unit_move E a b
  · exact (unit_move E a b).rename (Scene.names_self _) (Scene.names_comm _ _) (by
      rintro (i|i) (j|j) h <;> simp [side] at h ⊢)

theorem directed_bound (w : AbsoluteValue E ℝ) (up : Bool) :
    (directed E a b up).Bounded w 2 := by
  cases up
  · exact move_bound w a b
  · have he : Controls w (move E a b).L 2 := move_bound w a b
    exact he.rename (Equiv.refl _) (Equiv.sumComm ι ι)

variable {up : Bool} (F : Recipe (blank E X) (packets E b))
  (G : Recipe (packets E (leftOver a b up)) (blank E X))

def combine : Recipe (packets E a) (packets E (kept a b up)) :=
  Recipe.ofProcess (F.process.around (directed E a b up) (directed_unit E a b up) G.process)

theorem inputs (c : (X → ℕ) → ℝ) :
    (combine a b F G).inputs c = F.inputs c + G.inputs c := by
  change tally (join (join (voidOrder X) F.input) G.input) c = _
  simp only [tally_join,tally_void,zero_add]
  rfl

theorem outputs (c : (X → ℕ) → ℝ) :
    (combine a b F G).outputs c = F.outputs c + G.outputs c := by
  change tally (join G.output (join (voidOrder X) F.output)) c = _
  simp only [tally_join,tally_void,zero_add]
  rw [add_comm]
  rfl

theorem bound {b₀ : ℝ} (hf : F.Bounded w d) (hg : G.Bounded w b₀) :
    (combine a b F G).Bounded w (d*(2*b₀)) :=
  Process.Bounded.around hf (directed_bound a b w up) (directed_unit E a b up) hg

#print axioms bound
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
