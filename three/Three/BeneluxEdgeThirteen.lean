import Three.BeneluxEdgeSize

/-!
# The first odd-start remainder

At D=13(a+2) the quotient b/a is supported on 3 alone.
Consequently (b+1)/(a+1) is a power of two, but the centre
equation excludes divisibility by sixteen.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem odd_fourteen {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a)
    (bad : oddGcd a b < upperG a b) : 14*(a+2) ≤ gap a b := by
  obtain ⟨E,_,_,eq,lo,_⟩ := odd_plural ha lt left right l r odd bad
  by_cases good : 14 ≤ E
  · rw [eq,mul_comm 14]
    exact Nat.mul_le_mul_left _ good
  have e : E=13 := by omega
  subst E
  have co := oddGcd_coprime (b:=b+2) (by omega : 0<a+2)
  have j := jump (oddGcd_coprime (by omega : 0<a)) co bad
  rw [Nat.odd_iff] at odd
  have g : oddGcd a b = a := by
    unfold oddGcd
    rw [Nat.gcd_eq_left l,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a by omega),
      pow_zero,Nat.div_one]
  have h : upperG a b = a+2 := Nat.le_antisymm
    (Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1) (by unfold upperG; omega)
  have t : upperLow a b = 1 := by
    change (a+2) / upperG a b = 1
    rw [h,Nat.div_self (by omega)]
  have move := upper_move (by omega) lt
  rw [base_of_divides l r (by omega),one_mul,t,h,eq,Nat.mul_div_cancel_left _ (by omega)] at move
  have d : rad (high a b) ∣ 3^3 := (high_support (by omega) lt left).trans move.2
  have ah : a.gcd b * high a b = b := high_mul a b
  rw [Nat.gcd_eq_left l] at ah
  obtain ⟨q,pr,dq⟩ := Nat.exists_prime_and_dvd
    (show high a b ≠ 1 by intro w;rw [w,mul_one] at ah; omega)
  have dp : q ∣ rad (high a b) := Finset.dvd_prod_of_mem id
    (Nat.mem_primeFactors.mpr ⟨pr,dq,by intro w;rw [w,mul_zero] at ah; omega⟩)
  have q3 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
    (pr.dvd_of_dvd_pow (dp.trans d))
  subst q
  have not3 : ¬3 ∣ b+1 := by
    have : 3 ∣ b := by rw [←ah];exact dvd_mul_of_dvd_right dq _
    omega
  have s := (steps lt).2
  unfold low at s
  rw [Nat.gcd_eq_left r,Nat.div_self (by omega),Nat.gcd_eq_left l,eq] at s
  have big : 16 < high (a+1) (b+1) := by
    have := Nat.mul_le_mul (by omega : 2≤a) (by omega : 52 ≤ (a+2)*13)
    omega
  have pow : high (a+1) (b+1) = 2^(high (a+1) (b+1)).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp pd
    have py := pd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have px := Nat.dvd_of_mem_primeFactors (right.symm.subset
      (Nat.mem_primeFactors.mpr ⟨hp,py,by omega⟩))
    have k : p ∣ 2^2*3 := (Nat.dvd_gcd pd ((Nat.dvd_gcd px py).trans
      (dvd_pow_self _ (by decide : 2≠0)))).trans move.1
    rcases hp.dvd_mul.mp k with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      subst p; exact False.elim (not3 py)
  have n : 4 ≤ (high (a+1) (b+1)).primeFactorsList.length := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<2) no.le
    omega
  have d16 : 16 ∣ high (a+1) (b+1) := by rw [pow]; exact pow_dvd_pow _ n
  have mod : 13*(a+1)^2%16=12 := by
    have identity : 13*(a+1)^2=high (a+1) (b+1)+12 := by rw [s];ring
    omega
  have no : ∀ i : Fin 16, 13*i.val^2%16 ≠ 12 := by decide
  apply False.elim
  apply no ⟨(a+1)%16,Nat.mod_lt _ (by decide)⟩
  change 13*((a+1)%16)^2%16=12
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact mod

#print axioms odd_fourteen
end ErdosWoods.Three.Benelux.Descent
