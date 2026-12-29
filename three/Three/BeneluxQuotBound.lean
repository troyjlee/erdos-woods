import Three.BeneluxQuotRange
import Three.BeneluxRecipThree

/-! # Closing the last two multiplier cases below 531 -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem dividing_gap_531 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 531 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,hs,eq⟩ := dividing_gap_531_cases hx lt same l m r
  rcases hs with rfl|rfl|lo
  · exact (three_ninety_eight hx lt same l m r eq).elim
  · exact (four_forty_three hx lt same l m r eq).elim
  exact ⟨s,lo,eq⟩

#print axioms dividing_gap_531
end ErdosWoods.Three.Benelux.Shared
