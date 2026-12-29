import Three.Window.Numbers
import Three.Window.Units
import Three.Rule.UpperRule
import Three.Volume.Window

/-! The single factor comparison with a separate rounding allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Simultaneous Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)
open Rule (Label Expr Atom Measure first others mem_nodes sites filters goal sampled allowance_eq
  scale_big count_list others_length Valid)
open Threshold (Below Above allowance)

def source : Expr := .atom (.t .goal Finset.univ (10626/10000*e))

def each : Expr := w213154 (.node first) others Finset.univ (200000/100000*e)

def atGoal : Expr := .atom (.t .goal flagSet (20002/10000*e))

def atOrigin : Expr := .atom (.t .orig flagSet (price+20002/10000*e))

def degree : Expr := .atom (.c coeff gamma)

def combined : Expr := each

def factor : w793557 Axis Label where
  ϖ := .W
  g := price
  P := combined

def single : v922959 Axis Label where
  z := .goal
  T := Finset.univ
  θ := 20002/10000*e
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

def start : Label → ℝ := fun _ => 10626/10000*e

theorem each_count : w756867 each = nodeCount := by
  rw [each,count_list,others_length]

theorem combined_count : w756867 combined = nodeCount := each_count

theorem main_count : w756867 main = nodeCount+2 := by
  change w756867 combined + 1 + 1 = _
  rw [combined_count]

theorem main_small : w756867 main ≤ scale := by
  rw [main_count]
  decide +kernel

theorem condition (P : Atom → Prop)
    (grid : ∀ j, P (.t (.node j) Finset.univ (200000/100000*e)))
    (flag : P (.t .orig flagSet (price+20002/10000*e)))
    (deg : P (.c coeff gamma)) : main.v783589 P := by
  change (each.v783589 P ∧ _) ∧ _
  refine ⟨⟨?_,flag⟩,deg⟩
  rw [each,w213154,w689164.w103885]
  refine ⟨grid _,?_⟩
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,rfl⟩ := (mem_nodes v).mp (List.mem_cons_of_mem _ hv)
  exact grid j

theorem one_rule {r : v922959 Axis Label} (h : r ∈ table.rules) : r = single :=
  List.mem_singleton.mp h

theorem one_factor {f : w793557 Axis Label} (h : f ∈ single.pl) : f = factor :=
  List.mem_singleton.mp h

def Small : Atom → Prop := w667447.w231743 table.small

theorem main_ok : main.v783589 (fun a => Valid a ∧ Small a) := by
  have d : 0 ≤ gamma ∧ gamma ≤ scale := by
    unfold gamma e
    constructor <;> linarith only [scale_big]
  apply condition
  · intro j
    exact ⟨⟨⟨.s,Finset.mem_univ _⟩,by unfold e;norm_num,by unfold e;linarith only [scale_big]⟩,
      (show Label.node j ≠ .goal from by intro h;cases h)⟩
  · exact ⟨⟨⟨.W,by decide⟩,by unfold price e;norm_num,
      by unfold price e;linarith only [scale_big]⟩,
      (show Label.orig ≠ .goal from by intro h;cases h)⟩
  refine ⟨⟨coeff_le,⟨.W,?_⟩,d⟩,True.intro⟩
  apply NNReal.coe_le_coe.mp
  change (((1/2:ℝ≥0)):ℝ) ≤ rowPrice .W
  norm_num [rowPrice,unit]

theorem main_valid : main.v783589 (w667447.v364617 scale) :=
  w689164.v783589.mono (fun _ h => h.1) main_ok

theorem table_ok : table.v855993 := by
  constructor
  · change Fintype.card Axis ≤ scale ∧ 2 ≤ scale ∧ 0 < scale
    rw [Rule.axis_card]
    decide +kernel
  · exact ⟨Axis.s⟩
  · exact fun i => ⟨depth_pos i,depth_le i⟩
  · exact coeff_ok
  · exact (show Label.orig ≠ .goal from by intro h;cases h)
  · change w756867 main + 0 ≤ scale
    rw [Nat.add_zero]
    exact main_small
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨⟨⟨.s,Finset.mem_univ _⟩,?_,?_⟩,main_ok,?_⟩
  · change 0 ≤ 20002/10000*e;unfold e;norm_num
  · change 20002/10000*e ≤ scale;unfold e;linarith only [scale_big]
  intro f hf
  obtain rfl := one_factor hf
  exact ⟨rfl,price_pos.le⟩

-- The bound on the rules uses only an auxiliary starting width.
-- The actual initial values are checked separately in Graph.origin.
theorem start_ok : w522312 table (fun _ => 2*e) e := by
  intro r hr
  obtain rfl := one_rule hr
  change 2*e ≤ 2*e ∧ 2*e ≤ scale ∧ 2*e ≤ 20002/10000*e ∧ main.v783589 (w714560 (2*e))
  refine ⟨by unfold e;norm_num,by unfold e;linarith only [scale_big],by unfold e;norm_num,?_⟩
  apply condition
  · intro j;change 2*e ≤ 200000/100000*e;linarith only [e_pos]
  · change 2*e ≤ price+20002/10000*e;linarith only [price_pos,e_pos]
  trivial

#print axioms table_ok
#print axioms start_ok
end ErdosWoods.Three.Window
