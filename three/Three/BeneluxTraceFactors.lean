import Three.BeneluxTraceTable

/-!
# Restrictions on the prime divisors of the orbit index
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

structure IndexTest (z : ℤ) (m : ℕ) : Prop where
  pos : 0<z
  ev : 16∣z
  oddCase : 2∣m ∨ 64∣z
  classOf : ∀ {k : ℕ}, Odd k → k∣m → IsSquare (k*(U z k).toNat)
  doubled : ∀ {k : ℕ}, (2*k+1).Prime → 2*(2*k+1)∣m →
    ∃ A u : ℤ, z+2≤A ∧ 16∣A-2 ∧ ((↑(2*k+1:ℕ):ℤ)∣A-2 ∨ (↑(2*k+1:ℕ):ℤ)∣A+2) ∧
      U (A^2-4) (k+1)-U (A^2-4) k=u^2

theorem orbit_test {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) : IndexTest z (n+1) := by
  have h := even_trace pos even dx eq sq
  exact ⟨pos,h.1,h.2,orbit_divisor pos even dx eq sq,orbit_even_prime pos even dx eq sq⟩

namespace IndexTest
open ErdosWoods.Three.Benelux.Vieta.Bracket
variable {z : ℤ} {m : ℕ} (test : IndexTest z m)
include test

theorem high : 16≤z := by have := test.pos;have := test.ev;omega

theorem split {k : ℕ} (hp : (2*k+1).Prime) (d : 2*k+1∣m) :
    ((↑(2*k+1:ℕ):ℤ) ∣ z ∧ ∃ a : ℤ, U z (k+1)-U z k=a^2) ∨
    ((↑(2*k+1:ℕ):ℤ) ∣ z+4 ∧ (2*k+1)%8=1 ∧ ∃ a : ℤ, U z (k+1)+U z k=a^2) :=
  U.prime_split test.pos (by have := test.ev;omega) hp
    (test.classOf (Nat.odd_iff.mpr (by omega)) d)

theorem primes {p : ℕ} (hp : p.Prime) (d : p∣m) :
    (p:ℤ)∣z ∨ (p:ℤ)∣z+4 ∧ p%8=1 := by
  rcases hp.eq_two_or_odd with rfl|o
  · left;have := test.ev;omega
  obtain ⟨k,rfl⟩ := Nat.odd_iff.mpr o
  rcases test.split hp d with ⟨l,_⟩|⟨r,o,_⟩
  · exact Or.inl l
  exact Or.inr ⟨r,o⟩

theorem one_mod_four {p : ℕ} (hp : p.Prime) (d : p∣m) (low : p≤41) : p%4≠1 := by
  intro h
  have tab : ∀ t : Fin 42, t.val.Prime → t.val%4=1 →
      t.val=5 ∨ t.val=13 ∨ t.val=17 ∨ t.val=29 ∨ t.val=37 ∨ t.val=41 := by decide +kernel
  have u := test.high
  have e := test.ev
  rcases (show p=5 ∨ p=13 ∨ p=17 ∨ p=29 ∨ p=37 ∨ p=41 from tab ⟨p,by omega⟩ hp h)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases test.split (k:=2) hp d with ⟨_,_,f⟩|⟨_,o,_⟩
    · exact minus5 u e f
    · omega
  · rcases test.split (k:=6) hp d with ⟨_,_,f⟩|⟨_,o,_⟩
    · exact minus13 u e f
    · omega
  · rcases test.split (k:=8) hp d with ⟨_,_,f⟩|⟨_,_,_,f⟩
    · exact minus17 u e f
    exact plus17 u e f
  · rcases test.split (k:=14) hp d with ⟨_,_,f⟩|⟨_,o,_⟩
    · exact minus29 u e f
    · omega
  · rcases test.split (k:=18) hp d with ⟨a,_,f⟩|⟨_,o,_⟩
    · exact minus37 (by omega) e f
    · omega
  · rcases test.split (k:=20) hp d with ⟨a,_,f⟩|⟨a,_,_,f⟩
    · exact minus41 (by omega) e f
    exact plus41 (by omega) e f

theorem small_prime {p : ℕ} (hp : p.Prime) (d : p∣m) (o : p≠2) (low : p≤41) :
    ¬2∣m ∧ (p:ℤ)∣z ∧ p%4=3 := by
  have f := test.one_mod_four hp d low
  have u := hp.eq_two_or_odd
  have e := test.primes hp d
  refine ⟨?_,by omega,by omega⟩
  intro he
  have pd := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two o)).mul_dvd_of_dvd_of_dvd he d
  have tab : ∀ t : Fin 42, t.val.Prime → t.val%4=3 →
      t.val=3 ∨ t.val=7 ∨ t.val=11 ∨ t.val=19 ∨ t.val=23 ∨ t.val=31 := by decide +kernel
  have high := test.high
  rcases (show p=3 ∨ p=7 ∨ p=11 ∨ p=19 ∨ p=23 ∨ p=31 from tab ⟨p,by omega⟩ hp (by
    change p%4=3;omega)) with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨A,t,g,a,_,s⟩ := test.doubled (k:=1) hp pd
    exact twice3 (by omega) a s
  · obtain ⟨A,t,g,a,_,s⟩ := test.doubled (k:=3) hp pd
    exact twice7 (by omega) a s
  · obtain ⟨A,t,g,a,_,s⟩ := test.doubled (k:=5) hp pd
    exact twice11 (by omega) a s
  · obtain ⟨A,t,g,a,_,s⟩ := test.doubled (k:=9) hp pd
    exact twice19 (by omega) a s
  · obtain ⟨A,t,g,a,b,s⟩ := test.doubled (k:=11) hp pd
    exact twice23 (by omega) a s
  · obtain ⟨A,t,g,a,b,s⟩ := test.doubled (k:=15) hp pd
    exact twice31 (by omega) a s

theorem composite {k : ℕ} (d : 2*k+1∣m) (lo : 2*k+1≤41) :
    ∃ a : ℤ, U z (k+1)-U z k=a^2 := by
  refine (U.split test.pos (by have := test.ev;omega)
    (test.classOf (by simp) d)).1 ?_
  intro p hp dv
  have le := Nat.le_of_dvd (by omega : 0<2*k+1) dv
  exact (test.small_prime hp (dv.trans d) (by rintro rfl;omega) (le.trans lo)).2.1

theorem forbidden : ¬9∣m ∧ ¬21∣m ∧ ¬33∣m ∧ ¬49∣m := by
  refine ⟨fun d => ?_,fun d => ?_,fun d => ?_,fun d => ?_⟩
  · obtain ⟨a,h⟩ := test.composite (k:=4) d (by decide)
    exact minus9 test.high test.ev h
  · obtain ⟨a,h⟩ := test.composite (k:=10) d (by decide)
    exact minus21 test.high test.ev h
  · obtain ⟨a,h⟩ := test.composite (k:=16) d (by decide)
    exact minus33 test.high test.ev h
  · have q := test.small_prime (p:=7) (by decide) ((by decide : 7∣49).trans d)
      (by decide) (by decide)
    have t := test.oddCase.resolve_left q.1
    have a := q.2.1
    have b := test.pos
    have high : 448∣z := by omega
    have f := U.split test.pos (by omega) (test.classOf (k:=2*24+1) (by decide) d)
    obtain ⟨_,h⟩ := f.1 (by
      intro p hp dv
      have e := hp.dvd_of_dvd_pow (show p∣7^2 from dv)
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp e ▸ a)
    exact minus49 (by omega) high h

#print axioms small_prime
#print axioms forbidden
end IndexTest
end ErdosWoods.Three.Benelux.Vieta
