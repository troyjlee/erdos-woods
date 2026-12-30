import Three.BeneluxCenterNine
import Three.BeneluxSignFour

/-!
# Prime counts and valuation changes in a dividing triple

The primes at the center are disjoint from the four endpoint primes.
If all changes stay within a factor of nine at the center, there must
be a prime with a change below two alongside the jump above eight.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem dividing_six_primes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2) :
    6 ≤ (x*(x+1)*(x+2)).primeFactors.card := by
  have ends := dividing_four hx lt same l r
  have mid : 2≤(x+1).primeFactors.card := by
    by_contra! g
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show x+1≠1 by omega)
    have mem := hp.mem_primeFactors pd (by omega)
    have one (q : ℕ) (hq : q ∈ (x+1).primeFactors) : q=p :=
      Finset.card_le_one.mp (by omega : (x+1).primeFactors.card ≤ 1) q hq p mem
    let a := (x+1).primeFactorsList.length
    let b := (y+1).primeFactorsList.length
    have f : x+1=p^a := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      fun h d => one _ (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩)
    have e : y+1=p^b := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      fun h d => one _ ((same 1 (by decide)).symm.subset
        (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩))
    have pos : b≠0 := by intro z;rw [z,pow_zero] at e;omega
    apply centre_ne hx lt same (m:=b) (n:=a) (.inl pos)
    rw [f,e,←pow_mul,←pow_mul,mul_comm]
  have cp : (x*(x+2)).Coprime (x+1) :=
    Nat.Coprime.mul_left (by simp) (show (x+1).Coprime (x+1+1) by simp).symm
  rw [mul_right_comm,Nat.primeFactors_mul (by positivity) (by omega),
    Finset.card_union_of_disjoint cp.disjoint_primeFactors]
  omega

theorem center_profile {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x+1 ∧ 8*(x+1).factorization p < (y+1).factorization p ∧
      (y+1 ∣ (x+1)^9 → ∃ q : ℕ, q.Prime ∧ q ∣ x+1 ∧ q≠p ∧
        (y+1).factorization q < 2*(x+1).factorization q) := by
  obtain ⟨p,hp,dp,up⟩ := high_factor (by omega) (by omega) (same 1 (by decide))
    (Dividing.center_eight hx lt same l m r)
  refine ⟨p,hp,dp,up,?_⟩
  intro e
  by_contra! h
  apply Dividing.center_nine_of_square hx lt same l m r _ e
  rw [←Nat.factorization_le_iff_dvd (by positivity) (by omega),Nat.factorization_pow]
  intro q
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases mem : q ∈ (x+1).primeFactors
  · by_cases z : q=p
    · subst q;omega
    exact h q (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem) z
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at mem
  rw [mem];omega

theorem dividing_jumps_eight {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 8 else 6)*(x+i).factorization p < (y+i).factorization p := by
  have hx' := dividing_start hx lt same l m r
  intro i hi
  by_cases mid : i=1
  · subst i
    exact high_factor (by omega) (by omega) (same 1 (by decide))
      (Dividing.center_eight hx lt same l m r)
  simpa only [mid,↓reduceIte] using dividing_jumps (by omega) lt same l m r i hi

#print axioms dividing_six_primes
#print axioms center_profile
#print axioms dividing_jumps_eight
end ErdosWoods.Three.Benelux.Shared
