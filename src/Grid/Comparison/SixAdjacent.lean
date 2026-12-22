module

public import Grid.Comparison.SixExpansion
import Mathlib.Tactic.IntervalCases

/-!
# Certificates for common zeros of the two coordinates

The direct and reversed polynomials in adjacent rows have a determinant
equal to a constant times a power of 1-X. The extra factorial test shows
that no large prime divides that constant.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral.Slot

def previous (x : Slot) : Slot := ⟨x.k,x.i-1⟩

/-- Coefficients of the direct polynomial times the reversed one. -/
def convolve (x y : Slot) (j : ℕ) : ℕ :=
  (x.indices.map fun r => if r ≤ j ∧ j-r ≤ y.i then
    x.coeff r * y.coeff (y.i-(j-r)) else 0).sum

def lead (x : Slot) := x.convolve x.previous 0 - x.previous.convolve x 0

def Adjacent (x : Slot) : Prop :=
  if x.i = 0 then x.coeff 0 = 1 else
  x.lead ∣ (12*x.i+11).factorial ∧
    ∀ j ∈ List.range (x.i+x.previous.i+1),
      let a := x.convolve x.previous j
      let b := x.previous.convolve x j
      let term := x.lead * binom (x.i+x.previous.i) j
      if j % 2 = 0 then a = b + term else b = a + term

instance (x : Slot) : Decidable x.Adjacent := by
  unfold Adjacent
  dsimp only
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def AdjacentRange (start count : ℕ) : Prop :=
  ∀ x ∈ (Size.n50.slots.drop start).take count, x.Adjacent

instance (a b : ℕ) : Decidable (AdjacentRange a b) := by
  unfold AdjacentRange
  infer_instance

theorem adjacent_max (x : Slot) (hx : x ∈ Size.n50.slots) : x.Adjacent := by
  have blocks : Size.n50.slots = (List.range 10).flatMap
      (fun n => (Size.n50.slots.drop (8*n)).take 8) := by decide +kernel
  rw [blocks,List.mem_flatMap] at hx
  obtain ⟨n, hn, hx⟩ := hx
  have h : ∀ n ∈ List.range 10, AdjacentRange (8*n) 8 := by
    intro j hj
    have h10 := List.mem_range.mp hj
    interval_cases j <;> decide +kernel
  exact h n hn x hx

theorem adjacent {s : Size} {x : Slot} (hx : x ∈ s.slots) : x.Adjacent := by
  have h : ∀ x ∈ s.slots, x ∈ Size.n50.slots := by cases s <;> decide +kernel
  exact adjacent_max x (h _ hx)

#print axioms adjacent
end ErdosWoods.Comparison.Four.Spectral.Slot
