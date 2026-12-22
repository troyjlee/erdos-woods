module

public import Grid.Comparison.SixTaylor
import Mathlib.Tactic.IntervalCases

/-! # Finite check of all the Taylor coefficients used at either embedding -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def CheckRange (start count : ℕ) : Prop :=
  ∀ x ∈ (Size.n50.slots.drop start).take count, x.Checks

instance (a b : ℕ) : Decidable (CheckRange a b) := by
  unfold CheckRange
  infer_instance

theorem checks_max (x : Slot) (hx : x ∈ Size.n50.slots) : x.Checks := by
  have blocks : Size.n50.slots = (List.range 10).flatMap
      (fun n => (Size.n50.slots.drop (8*n)).take 8) := by decide +kernel
  rw [blocks,List.mem_flatMap] at hx
  obtain ⟨n, hn, hx⟩ := hx
  have h : ∀ n ∈ List.range 10, CheckRange (8*n) 8 := by
    intro j hj
    have h10 := List.mem_range.mp hj
    interval_cases j <;> decide +kernel
  exact h n hn x hx

theorem checks {s : Size} {x : Slot} (hx : x ∈ s.slots) : x.Checks := by
  have h : ∀ x ∈ s.slots, x ∈ Size.n50.slots := by cases s <;> decide +kernel
  exact checks_max x (h _ hx)

#print axioms checks
end ErdosWoods.Comparison.Four.Spectral
