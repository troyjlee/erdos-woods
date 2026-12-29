import Three.BeneluxQuotRange
import Three.BeneluxQuotPure
import Three.BeneluxQuotTwin
import Three.BeneluxRecipThree
import Three.BeneluxRecipNine

/-!
# The multiplier of a dividing triple is at least 849

The residue check isolates six candidates. The two endpoint periods,
a common power at adjacent positions and the special square factor at 3
exclude the six without bounding the size of x or y.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem dividing_gap_849 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 849 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,low,eq⟩ := dividing_gap_849_cases hx lt same l m r
  refine ⟨s,?_,eq⟩
  rcases low with rfl|rfl|rfl|rfl|rfl|rfl|bound
  · exact (three_ninety_eight hx lt same l m r eq).elim
  · exact (four_forty_three hx lt same l m r eq).elim
  · exact (five_thirty_one hx lt same l m r eq).elim
  · exact (five_eighty_seven hx lt same l m r eq).elim
  · exact (eight_oh_three hx lt same l m r eq).elim
  · exact (eight_twenty_seven hx lt same l m r eq).elim
  exact bound

#print axioms dividing_gap_849
end ErdosWoods.Three.Benelux.Shared
