import Three.Rule.Setup

/-! # Counting the leaves of the single-factor rule -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


theorem count_list (w : Label) (ws : List Label) (T : Finset Axis) (c : ℝ) :
    w756867 (w213154 w ws T c) = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change 1 + w756867 (w213154 w xs T c) = _
    rw [ih,List.length_cons]
    omega

theorem each_count : w756867 each = nodeCount := by
  rw [each,count_list,others_length]

theorem combined_count : w756867 combined = nodeCount := each_count

theorem main_count : w756867 main = nodeCount+2 := by
  change w756867 combined + 1 + 1 = _
  rw [combined_count]

def capacity : ℕ := (5*16+2)*(2*nodeCount+11)

theorem capacity_small : capacity < 2^252 := by decide +kernel

theorem main_small : w756867 main ≤ scale := by
  rw [main_count]
  decide +kernel

theorem condition (P : Atom → Prop)
    (grid : ∀ j, P (.t (.node j) Finset.univ (16*e)))
    (flag : P (.t .orig flagSet (price+5*e)))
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

#print axioms main_count
end ErdosWoods.Three.Rule
