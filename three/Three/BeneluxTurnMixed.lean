import Three.BeneluxTurnEndpoints
import Three.BeneluxRegularUniform
import Three.BeneluxDividingMixed

/-! # The 22, 9, 22 obstruction for an all-dividing triple -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem ninth_twelve {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^12) ∧ (¬ y+2∣(x+2)^12) ∧ ¬(y∣x^22 ∧ y+2∣(x+2)^22) := by
  have large := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · obtain ⟨_,left,right,both⟩ := even_multiplier_jumps hx lt same l m r cap gap
      (Nat.even_iff.mp even)
    refine ⟨fun h => left (h.trans (pow_dvd_pow _ (by decide))),
      fun h => right (h.trans (pow_dvd_pow _ (by decide))),?_⟩
    rintro ⟨a,b⟩
    exact both ⟨a.trans (pow_dvd_pow _ (by decide)),b.trans (pow_dvd_pow _ (by decide))⟩
  exact Dividing.Nine.Turn.odd_twenty_two hx lt same l m r gap (Nat.odd_iff.mp odd) cap

theorem no_mixed_22 {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ¬ (y ∣ x^22 ∧ y+1 ∣ (x+1)^9 ∧ y+2 ∣ (x+2)^22) := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  rintro ⟨a,b,c⟩
  exact (ninth_twelve hx lt same l m r b).2.2 ⟨a,c⟩

theorem dividing_jump_22 {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 9 else 22)*(x+i).factorization p < (y+i).factorization p := by
  have some : ∃ i < 3, ¬ y+i∣(x+i)^(if i=1 then 9 else 22) := by
    by_contra! all
    exact no_mixed_22 lt same div ⟨all 0 (by decide),all 1 (by decide),all 2 (by decide)⟩
  obtain ⟨i,hi,d⟩ := some
  have pos : 0<x+i := by
    by_contra! h
    have bad := div i hi
    rw [show x+i=0 by omega,zero_dvd_iff] at bad
    omega
  exact ⟨i,hi,high_factor pos (by omega) (same i hi) d⟩

theorem even_center_297 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9) :
    2^297<x+1 ∧ (60∣x+1 ∨ 8∣x+1) ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧
    ¬(y∣x^118 ∧ y+2∣(x+2)^118) := by
  have large := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have es : s%2=0 := by
    by_contra b
    have := Dividing.Nine.sixteen_endpoints hx lt same m gap (by omega)
    have id : (x+1)^2=x*(x+2)+1 := by ring
    have h : 2∣(x+1)^2 := dvd_pow even (by decide)
    omega
  obtain ⟨size,ends⟩ := even_multiplier_jumps hx lt same l m r cap gap es
  exact ⟨size,(even_center_ninth hx lt same l m r even cap).2.1,ends⟩

#print axioms even_center_297
#print axioms ninth_twelve
#print axioms no_mixed_22
#print axioms dividing_jump_22
end ErdosWoods.Three.Benelux.Shared
