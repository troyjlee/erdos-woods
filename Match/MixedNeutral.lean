import Match.MixedBounds

/-! # Neutral primes for unrestricted and mixed centre quotients -/

set_option autoImplicit false
set_option exponentiation.threshold 750
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three
open Benelux

variable {x y p j W V : ℕ}

/-- Removing any repeated prime power from the centre quotient leaves
a cofactor whose simple part pays for every (1,2)-prime. -/
theorem mixed_simple_cofactor (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (jump : 2≤j)
    (v : y+1=(x+1)*(p^j*W)) :
    x+1 < 2^311*((singlePart (y+1))^2 * singlePart W)^5 := by
  have step := Mixed.cofactor (by omega) (by omega) hp jump v
  exact (match_simple_step lt same div).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_of_dvd (singlePart_pos _) step)) _))

theorem mixed_simple_neutral (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (jump : 2≤j)
    (v : y+1=(x+1)*(p^j*W)) (large : 2^311*(singlePart W)^5≤x+1) :
    ∃ r : ℕ, r.Prime ∧ ¬r∣p^j*W ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  have ne : singlePart (y+1)≠1 := by
    have := mixed_simple_cofactor lt same div hp jump v
    intro eq
    rw [eq,one_pow,one_mul] at this
    exact large.not_gt this
  obtain ⟨r,pr,a,b⟩ := singlePart_witness (by omega) (by omega)
    (same 1 (by decide)) (div 1 (by decide)) ne
  refine ⟨r,pr,?_,a,b⟩
  intro hit
  have sq : r^2∣y+1 := by
    rw [v,sq]
    exact Nat.mul_dvd_mul (Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)) hit
  have := (pr.pow_dvd_iff_le_factorization (by omega : y+1≠0)).mp sq
  omega

theorem match_simple_neutral_343 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^343≤x+1) :
    ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  apply singlePart_witness (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide))
  intro eq
  have := match_simple_product lt same div
  rw [eq,one_pow,mul_one] at this
  exact large.not_gt this

/-- At least one prime is absent from the whole quotient and occurs
with multiplicity at most two, even when the quotient is mixed. -/
theorem match_low_neutral (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (v : y+1=(x+1)*V)
    (large : 2^70≤x+1 ∨ (2^58*(matchedLayer (x+1) (y+1) 1 2)^2≤x+1)) :
    ∃ r : ℕ, r.Prime ∧ r∣x+1 ∧ ¬r∣V ∧
      (x+1).factorization r=(y+1).factorization r ∧ (y+1).factorization r≤2 := by
  have some :
      ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=(y+1).factorization r ∧
        1≤(y+1).factorization r ∧ (y+1).factorization r≤2 := by
    by_cases one : singlePart (y+1)=1
    · have ne : matchedLayer (x+1) (y+1) 2 2≠1 := by
        intro eq
        rcases large with l|l
        · have := match_double_product lt same div
          rw [one,eq,one_pow,one_mul,one_pow,mul_one] at this
          exact l.not_gt this
        have := match_double_step lt same div
        rw [one,eq,one_pow,one_mul,one_mul] at this
        exact l.not_gt this
      obtain ⟨r,pr,a,b⟩ := Mixed.layer_hit ne
      exact ⟨r,pr,by omega,by omega,by omega⟩
    obtain ⟨r,pr,a,b⟩ := singlePart_witness (by omega) (by omega)
      (same 1 (by decide)) (div 1 (by decide)) one
    exact ⟨r,pr,by omega,by omega,by omega⟩
  obtain ⟨r,pr,e,a,b⟩ := some
  refine ⟨r,pr,Nat.dvd_of_factorization_pos (by omega),?_,e,b⟩
  have vp := Nat.pos_of_mul_pos_left (show 0<(x+1)*V by omega)
  intro hit
  have := pr.factorization_pos_of_dvd vp.ne' hit
  rw [v,Nat.factorization_mul (by omega) vp.ne', Finsupp.add_apply] at e
  omega

/-- A lower bound specific to a mixed quotient with no simple
neutral prime. -/
theorem mixed_forced_cofactor (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (jump : 2≤j)
    (v : y+1=(x+1)*(p^j*W)) (absent : singlePart (y+1)=1) :
    x+1 < 2^311*(singlePart W)^5 ∧ x+1<2^343 ∧
      x+1 < 2^70*(matchedLayer (x+1) (y+1) 2 2)^2 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [absent,one_pow,one_mul] using mixed_simple_cofactor lt same div hp jump v
  · simpa only [absent,one_pow,mul_one] using match_simple_product lt same div
  simpa only [absent,one_pow,one_mul] using match_double_product lt same div

#print axioms mixed_simple_neutral
#print axioms match_simple_neutral_343
#print axioms match_low_neutral
#print axioms mixed_forced_cofactor
end ErdosWoods.Three
