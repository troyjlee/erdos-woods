import Three.BeneluxDividingNine
import Three.BeneluxEvenEndpoints
import Three.BeneluxLastEndpoints

/-!
# The mixed endpoint and center obstruction

A ninth power at the center forces a ratio above nine at each
endpoint, with a ratio above eighteen at one of them.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem ninth_both {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^9) ∧ (¬ y+2∣(x+2)^9) ∧ ¬(y∣x^18 ∧ y+2∣(x+2)^18) := by
  have large := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · obtain ⟨left,right,both⟩ := ninth_twenty hx lt same l m r gap even cap
    refine ⟨fun h => left (h.trans (pow_dvd_pow _ (by decide))),
      fun h => right (h.trans (pow_dvd_pow _ (by decide))),?_⟩
    rintro ⟨a,b⟩
    exact both ⟨a.trans (pow_dvd_pow _ (by decide)),b.trans (pow_dvd_pow _ (by decide))⟩
  exact Dividing.Nine.odd_endpoints hx lt same l m r gap (Nat.odd_iff.mp odd) cap

theorem no_mixed_powers {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ¬ (y ∣ x^18 ∧ y+1 ∣ (x+1)^9 ∧ y+2 ∣ (x+2)^18) := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  rintro ⟨a,b,c⟩
  exact (ninth_both hx lt same l m r b).2.2 ⟨a,c⟩

theorem dividing_jump_mixed {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 9 else 18)*(x+i).factorization p < (y+i).factorization p := by
  have some : ∃ i < 3, ¬ y+i∣(x+i)^(if i=1 then 9 else 18) := by
    by_contra! all
    exact no_mixed_powers lt same div ⟨all 0 (by decide),all 1 (by decide),all 2 (by decide)⟩
  obtain ⟨i,hi,d⟩ := some
  have pos : 0<x+i := by
    by_contra! h
    have bad := div i hi
    rw [show x+i=0 by omega,zero_dvd_iff] at bad
    omega
  exact ⟨i,hi,high_factor pos (by omega) (same i hi) d⟩

#print axioms ninth_both
#print axioms no_mixed_powers
#print axioms dividing_jump_mixed
end ErdosWoods.Three.Benelux.Shared
