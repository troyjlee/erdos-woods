import Three.Bridge.Cutoff
import P.M67108

/-!
# The single rule as an instance of project 11

The label of the origin differs from the label of the zero parameter.
The set of small labels consists of the origin and all grid labels.
The only factor in the rule is the coordinate W at the target.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open Blocks (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


inductive Label
  | orig | goal | node (j : Box)

abbrev Atom := w667447 Axis Label
abbrev Expr := w689164 Atom
abbrev Measure := Expr → Expr → ℝ

def first : Box := fun _ => 0

def others : List Label := (Finset.univ.erase first).toList.map Label.node

theorem mem_nodes (v : Label) :
    v ∈ Label.node first :: others ↔ ∃ j, v = Label.node j := by
  classical
  simp only [others,List.mem_cons,List.mem_map,Finset.mem_toList,Finset.mem_erase,
    Finset.mem_univ,and_true]
  constructor
  · rintro (rfl|⟨j,_,rfl⟩)
    · exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨j,rfl⟩
  by_cases h : j = first
  · exact .inl (congrArg Label.node h)
  exact .inr ⟨j,h,rfl⟩

theorem box_card : Fintype.card Box = nodeCount := by
  simp only [Box,Fintype.card_pi,Fintype.card_fin,nodeCount]

theorem box_small : nodeCount < 2^497 := by decide +kernel

theorem others_length : others.length + 1 = nodeCount := by
  rw [others,List.length_map,Finset.length_toList,
    Finset.card_erase_of_mem (Finset.mem_univ first),Finset.card_univ,box_card]
  exact Nat.sub_add_cancel (by decide +kernel)

def coeff (i : Axis) : ℝ≥0 := ⟨heights i,by unfold heights;positivity⟩

def source : Expr := .atom (.t .goal Finset.univ (3*e))

def each : Expr := w213154 (.node first) others Finset.univ (30*e)

def origin : Expr := .atom (.t .orig originSet (6*e))

def atGoal : Expr := .atom (.t .goal flagSet (6*e))

def atOrigin : Expr := .atom (.t .orig flagSet (price+6*e))

def degree : Expr := .atom (.c coeff gamma)

def combined : Expr := each ⊓ origin

def factor : w793557 Axis Label where
  ϖ := .W
  g := price
  P := combined

def single : v922959 Axis Label where
  z := .goal
  T := Finset.univ
  θ := 6*e
  ω := coeff
  γ := gamma
  pl := [factor]

def main : Expr := single.K .orig

theorem main_eq : main = (combined ⊓ atOrigin) ⊔ degree := rfl

def table : w673368 where
  ι := Axis
  V := Label
  k := scale
  n := 2
  dep := depth
  τ := coeff
  o := .orig
  small := {v | v ≠ .goal}
  rules := [single]

def start : Label → ℝ := fun _ => 3*e

def smallSite (a : Data N) (j : Box) : Axis → ℤ :=
  identify (graph (weight a.row)) (sample j)

def nums (a : Data N) (q : ℕ) : Label → Axis → ℤ
  | .orig => 0
  | .goal => num a q
  | .node j => smallSite a j

def powers (a : Data N) (q : ℕ) : Label → Axis → ℕ
  | .goal => den a q
  | _ => 0

def sites (a : Data N) (q : ℕ) (t : ℤ) : Label → Axis → ℤ
  | .orig => 0
  | .goal => special a q t
  | .node j => smallSite a j

omit [Fact p.Prime] in
theorem congruences (a : Data N) (ht : Inverse q p t) (v : Label) :
    E.w093809 q ((p:ℤ)^table.n) (nums a q v) (powers a q v) (sites a q t v) := by
  cases v
  · intro i;simp [powers,sites,nums]
  · exact lift_mod a ht
  intro i;simp [powers,sites,nums]

end ErdosWoods.Three.Rule
