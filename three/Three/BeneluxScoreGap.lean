import Three.BeneluxScoreSquares
import Three.BeneluxScoreSeventy
import Three.BeneluxScoreParity
import Three.BeneluxEdgeRangeNext
import Three.BeneluxScoreConsecutive
import Three.BeneluxScoreOpposite

/-!
# A lower bound on the gap of a dividing triple

Two prime divisors of s+1 and the valuation at the center leave only
51 and 77 below 101. Both force square endpoint quotients, inconsistent
with the lower bound on s for two squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced Descent

theorem dividing_gap_101 {x y : ℕ} (hx : 1 < x) (lt : x < y)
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

/-- The opposite endpoint prime and the three quotient classes exclude
every further multiplier up to and including 217. -/
theorem dividing_gap {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 218 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨L,s,_,jump,eq,side⟩ := dividing_frame hx lt same l m r
  have low : 101 ≤ s := by
    obtain ⟨t,ht,e⟩ := dividing_gap_101 hx lt same l m r
    have st := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans e)
    exact st.symm ▸ ht
  have pr := endpoint_primes hx lt same l r eq
  have h := residue_cutoff (by omega) jump side pr low (endpoint_residue hx lt same l r eq)
  have start : 124 ≤ s := by
    by_contra! small
    rcases (show s=122 ∨ s=123 by omega) with rfl|rfl
    · exact one_twenty_two hx lt same l r eq
    exact one_twenty_three hx lt same l m r eq
  have test := residue_range (by omega) jump side start (endpoint_residue_prime hx lt same l r eq)
  have next := consecutive_multipliers hx lt same l m r eq (by omega)
  exact ⟨s,by omega,eq⟩

/-- All quantities here are determined by the two starting values. -/
def GapCandidate (x y : ℕ) : Prop :=
  ∃ s : ℕ, 218 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
    (∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*(x+1)*q]) ∧
    (∃ a b c : ℕ, MultiplierClass s (s+1) a ∧ MultiplierClass s (s-2) b ∧
      MultiplierClass s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1) ∧
    ¬(∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2)

theorem gap_candidate {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    GapCandidate x y := by
  obtain ⟨s,lo,eq⟩ := dividing_gap hx lt same l m r
  exact ⟨s,lo,eq,endpoint_residue_prime hx lt same l r eq,
    multiplier_classes hx lt same l m r (by omega) eq,endpoint_no_squares hx lt same⟩

#print axioms dividing_gap
#print axioms gap_candidate
end ErdosWoods.Three.Benelux.Shared
