import Three.BeneluxQuotEven
import Three.BeneluxEndpointSix
import Three.BeneluxQuotClasses
import Three.BeneluxCenterDependence
import Three.BeneluxQuotRank

/-! # Necessary conditions when all three smaller entries divide -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem dividing_gap_1154 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 1154 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,lo,eq⟩ := dividing_gap_1129 hx lt same l m r
  obtain ⟨t,cases,et⟩ := dividing_gap_1154_cases hx lt same l m r
  have st := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans et)
  refine ⟨s,?_,eq⟩
  by_contra! small
  rw [show s=1129 by omega] at eq
  exact eleven_twenty_nine hx lt same l m r eq

theorem cubic_gap {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    577*x*(x+1)*(x+2) ≤ y-x := by
  obtain ⟨s,lo,eq⟩ := dividing_gap_1154 hx lt same l m r
  linarith only [eq,Nat.mul_le_mul_left (x*(x+1)*(x+2)) lo]

#print axioms dividing_gap_1154
#print axioms cubic_gap

/-- A candidate for the branch in which all three divisions hold. -/
def DividingCandidate (x y : ℕ) : Prop :=
  ∃ s : ℕ, 1154 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s ∧
    (∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*(x+1)*q]) ∧
    (∃ a b c : ℕ, MultiplierClass s (s+1) a ∧ MultiplierClass s (s-2) b ∧
      MultiplierClass s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1 ∧
      (s%2 = 1 → b%4 = 1) ∧ (∃ z : ℕ, 2*a*z^2 ≡ 2 [MOD x+1]) ∧
      (∃ z : ℕ, 2*c*z^2 ≡ 2 [MOD x+1]) ∧ (∃ z : ℕ, 2*b*z^2 ≡ 2 [MOD a]) ∧
      (∃ z : ℕ, 2*b*z^2 ≡ 2 [MOD c])) ∧
    (¬∃ u v : ℕ, y=x*u^2 ∧ y+2=(x+2)*v^2) ∧
    3 ≤ (s+1).primeFactors.card ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)) ∧
    ¬ y ∣ x^6 ∧ ¬ y+1 ∣ (x+1)^7 ∧ ¬ y+2 ∣ (x+2)^6

theorem dividing_candidate {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    DividingCandidate x y := by
  obtain ⟨s,lo,eq⟩ := dividing_gap_1154 hx lt same l m r
  obtain ⟨a,b⟩ := Dividing.endpoint_six hx lt same l m r
  exact ⟨s,lo,eq,endpoint_residue_prime hx lt same l r eq,
    residue_classes hx lt same l m r (by omega) eq,endpoint_no_squares hx lt same,
    multiplier_three hx lt same l r eq,fun _ => centre_not_power hx lt same l m r eq,
    a,Dividing.center_seven hx lt same l m r,b⟩

theorem dividing_jumps {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 7 else 6)*(x+i).factorization p < (y+i).factorization p := by
  obtain ⟨a,b⟩ := Dividing.endpoint_six hx lt same l m r
  have c := Dividing.center_seven hx lt same l m r
  intro i hi
  apply high_factor (by omega) (by omega) (same i hi)
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact a
  · exact c
  · exact b

#print axioms dividing_candidate
#print axioms dividing_jumps
end ErdosWoods.Three.Benelux.Shared
