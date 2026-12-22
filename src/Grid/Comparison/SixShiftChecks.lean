module

public import Grid.Comparison.SixShifts
import Mathlib.Tactic.IntervalCases

/-! # Finite check of all selected shared columns at both embeddings -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def ShiftRange (start count : ℕ) : Prop :=
  ∀ x ∈ (Size.n50.slots.drop start).take count, x.ShiftChecks

instance (a b : ℕ) : Decidable (ShiftRange a b) := by
  unfold ShiftRange
  infer_instance

theorem shift_checks_max (x : Slot) (hx : x ∈ Size.n50.slots) : x.ShiftChecks := by
  have blocks : Size.n50.slots = (List.range 10).flatMap
      (fun n => (Size.n50.slots.drop (8*n)).take 8) := by decide +kernel
  rw [blocks,List.mem_flatMap] at hx
  obtain ⟨n, hn, hx⟩ := hx
  have h : ∀ n ∈ List.range 10, ShiftRange (8*n) 8 := by
    intro j hj
    have h10 := List.mem_range.mp hj
    interval_cases j <;> decide +kernel
  exact h n hn x hx

theorem shift_checks {s : Size} {x : Slot} (hx : x ∈ s.slots) : x.ShiftChecks := by
  have h : ∀ x ∈ s.slots, x ∈ Size.n50.slots := by cases s <;> decide +kernel
  exact shift_checks_max x (h _ hx)

#print axioms shift_checks
end ErdosWoods.Comparison.Four.Spectral
