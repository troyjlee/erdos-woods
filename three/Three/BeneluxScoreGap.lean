import Three.BeneluxScoreSquares
import Three.BeneluxScoreSeventy
import Three.BeneluxScoreParity
import Three.BeneluxEdgeSieveNext

/-!
# A lower bound on the gap of a dividing triple

Two prime divisors of s+1 and the valuation at the center leave only
51 and 77 below 101. Both force square endpoint quotients, inconsistent
with the lower bound on s for two squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced Descent

theorem dividing_gap {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 101 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨L,s,cent,jump,eq,side⟩ := dividing_frame hx lt same l m r
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  have pr := endpoint_primes hx lt same l r eq
  refine ⟨s,?_,eq⟩
  rcases gap_sieve_next (by omega) m cent jump cp side pr (same 1 (by decide)) with
    ⟨rfl,seven⟩|⟨rfl,five⟩|h
  · obtain ⟨⟨u,v,a,b⟩,lo⟩ := fifty_one hx lt same l r eq seven
    exact (lo.not_gt (square_score_gap (by omega) lt (by decide) eq a b)).elim
  · obtain ⟨⟨u,v,a,b⟩,lo⟩ := seventy_seven hx lt same l r eq five
    exact (lo.not_gt (square_score_gap (by omega) lt (by decide) eq a b)).elim
  exact h

/-- All quantities here are determined by the two starting values. -/
def GapCandidate (x y : ℕ) : Prop :=
  ∃ s : ℕ, 101 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ x+1 ∧ ¬v ∣ x+1) ∧
    ((∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2) → (x+1)^2 < s)

theorem gap_candidate {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    GapCandidate x y := by
  obtain ⟨s,lo,eq⟩ := dividing_gap hx lt same l m r
  refine ⟨s,lo,eq,endpoint_primes hx lt same l r eq,?_⟩
  rintro ⟨u,v,a,b⟩
  exact square_score_gap (by omega) lt (by omega) eq a b

#print axioms dividing_gap
#print axioms gap_candidate
end ErdosWoods.Three.Benelux.Shared
