import Three.BeneluxDescentOdd

/-!
# Prime-power obstructions with no bound on the exponent

When the compressed difference is a prime power smaller than the rising
quotient, it equals the full square of the common p-part. This holds for
either choice of centre, without any divisibility assumptions on the inputs.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem Centre.prime_power {x y L W E p j : ℕ} (c : Centre x y L W E)
    (hx : 0 < x) (lt : x < y) (same : x.primeFactors = y.primeFactors)
    (hp : p.Prime) (eq : spread W E = p^j) (large : p^j < high x y) :
    high x y = p^((high x y).factorization p) ∧ j = 2*(x.gcd y).factorization p := by
  have q := (high_support hx lt same).trans (c.rising_dvd hx)
  rw [eq] at q
  have sub : (high x y).primeFactors ⊆ ({p} : Finset ℕ) := by
    intro t h
    have d : t ∣ rad (high x y) := Finset.dvd_prod_of_mem id h
    have pt := Nat.prime_of_mem_primeFactors h
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pt hp).mp
      (pt.dvd_of_dvd_pow (d.trans q)))
  have pos : 0 < high x y := (Nat.zero_le _).trans_lt large
  have power : high x y = p^((high x y).factorization p) := by
    rw [← Finset.prod_singleton (f:=fun t : ℕ => t^((high x y).factorization t)) p]
    refine (Nat.prod_primeFactors_pow_factorization pos.ne').trans (Finset.prod_subset sub ?_)
    intro t ht h
    rw [Finset.mem_singleton.mp ht] at h ⊢
    have dv : ¬p ∣ high x y := fun d => h (Nat.mem_primeFactors.mpr ⟨hp,d,pos.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd dv,pow_zero]
  refine ⟨power,?_⟩
  have more : j < (high x y).factorization p := by
    by_contra! h
    exact large.not_ge (power.trans_le (Nat.pow_le_pow_right hp.pos h))
  have dv : p^j ∣ high x y := by rw [power]; exact pow_dvd_pow _ more.le
  have a := c.compression hx
  rw [eq,Nat.gcd_eq_right dv] at a
  have val := congrArg (fun n : ℕ => n.factorization p) a
  have pp := Nat.gcd_pos_of_pos_left y hx
  simp only [Nat.factorization_gcd pos.ne' (show (x.gcd y)^2 ≠ 0 by positivity),
    Nat.factorization_pow, Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,mul_one] at val
  omega

/-- A failure at D=(a+2)(1+p^j) forces exactly two times the valuation
of a+1 as the exponent of p. Only the second support hypothesis is needed. -/
theorem prime_power_test {a b p j : ℕ} (ha : 1 < a) (lt : a < b)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a) (hp : p.Prime)
    (hj : j ≠ 2*(a+1).factorization p)
    (eq : gap a b = (a+2)*(1+p^j)) : upperG a b ≤ oddGcd a b := by
  by_contra! bad
  have small := jump (oddGcd_coprime (by omega : 0<a))
    (oddGcd_coprime (by omega : 0<a+2)) bad
  change oddGcd a b+2 ≤ upperG a b at small
  rw [Nat.odd_iff] at odd
  have g : oddGcd a b = a := by
    unfold oddGcd
    rw [Nat.gcd_eq_left l,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a by omega),
      pow_zero,Nat.div_one]
  have h : upperG a b = a+2 := Nat.le_antisymm
    (Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1) (by omega)
  have t : upperLow a b = 1 := by
    change (a+2) / upperG a b = 1
    rw [h,Nat.div_self (by omega)]
  have c := upper_centre lt
  have div : gap a b / upperG a b = 1+p^j := by
    rw [h,eq,Nat.mul_div_cancel_left _ (by omega)]
  rw [base_of_divides l r (by omega), t, one_mul, div] at c
  have large : p^j < high (a+1) (b+1) := by
    rw [(steps lt).2,Nat.gcd_eq_left l,eq]
    have f := Nat.le_mul_of_pos_left (1+p^j) (show 0<a+2 by omega)
    have d := Nat.le_mul_of_pos_left ((a+2)*(1+p^j)) (show 0<a by omega)
    omega
  have val := (c.prime_power (by omega) (by omega) right hp
    (show spread 1 (1+p^j) = p^j by unfold spread; omega) large).2
  rw [Nat.gcd_eq_left r] at val
  exact hj val

/-- For two dividing entries and odd a, no power of a prime to an odd
exponent can give a failure at D=(a+2)(1+p^j). -/
theorem odd_prime_power {a b p j : ℕ} (ha : 1 < a) (lt : a < b)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a) (hp : p.Prime) (hj : Odd j)
    (eq : gap a b = (a+2)*(1+p^j)) : upperG a b ≤ oddGcd a b := by
  apply prime_power_test ha lt right l r odd hp _ eq
  rw [Nat.odd_iff] at hj
  omega

#print axioms Centre.prime_power
#print axioms prime_power_test
#print axioms odd_prime_power
end ErdosWoods.Three.Benelux.Descent
