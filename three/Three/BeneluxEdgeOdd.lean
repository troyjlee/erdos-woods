import Three.BeneluxEdgePower

/-!
# A compressed gap minus one cannot be a prime power

For an odd initial entry with both divisibilities, any failure of the upper
odd gcd comparison forces the entire exterior entry a+2 to divide the
reduced gap. After removing a+2 the predecessor has at least two distinct
prime factors, one of which occurs at least twice.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem odd_gap_ne {a b p j : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a) (hp : p.Prime) :
    gap a b ≠ (a+2)*(1+p^j) := by
  intro eq
  have u := (steps lt).2
  unfold low at u
  rw [Nat.gcd_eq_left r,Nat.div_self (Nat.succ_pos _),Nat.gcd_eq_left l,eq] at u
  have y : b+1=(a+1)*high (a+1) (b+1) := by
    have f := high_mul (a+1) (b+1)
    rw [Nat.gcd_eq_left r] at f
    exact f.symm
  have d : a+2 ∣ b+2 := by
    rw [show b+2=(b+1)+1 by omega,y,u]
    exact ⟨1+(a+1)*a*(1+p^j),by ring⟩
  rw [Nat.odd_iff] at odd
  have h : upperG a b = a+2 := by
    unfold upperG oddGcd
    rw [Nat.gcd_eq_left d,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a+2 by omega),
      pow_zero,Nat.div_one]
  have g : oddGcd a b = a := by
    unfold oddGcd
    rw [Nat.gcd_eq_left l,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a by omega),
      pow_zero,Nat.div_one]
  have bad : oddGcd a b < upperG a b := by omega
  have ej : j=2*(a+1).factorization p := of_not_not fun n => bad.not_ge
    (prime_power_test ha lt right l r (Nat.odd_iff.mpr odd) hp n eq)
  have vpos : 0 < (a+1).factorization p := by
    obtain ⟨E,e,low,_⟩ := odd_failure ha lt left right l r (Nat.odd_iff.mpr odd) bad
    have same := Nat.eq_of_mul_eq_mul_left (show 0<a+2 by omega) (e.symm.trans eq)
    by_contra! hv
    rw [show j=0 by omega,pow_zero] at same
    omega
  have c := upper_centre lt
  have t : upperLow a b = 1 := by
    change (a+2) / upperG a b = 1
    rw [h,Nat.div_self (by omega)]
  have div : gap a b / upperG a b = 1+p^j := by
    rw [h,eq,Nat.mul_div_cancel_left _ (by omega)]
  rw [base_of_divides l r (by omega), t, one_mul, div] at c
  have large : p^j < high (a+1) (b+1) := by
    rw [u]
    have f := Nat.le_mul_of_pos_left (1+p^j) (show 0<a+2 by omega)
    have e := Nat.le_mul_of_pos_left ((a+2)*(1+p^j)) (show 0<a by omega)
    omega
  let k := (high (a+1) (b+1)).factorization p
  have pk : high (a+1) (b+1) = p^k := (c.prime_power (by omega) (by omega) right hp
    (show spread 1 (1+p^j) = p^j by unfold spread; omega) large).1
  have hk : 0 < k := by
    by_contra! zero
    rw [show k=0 by omega,pow_zero] at pk
    have : 0<p^j := Nat.pow_pos hp.pos
    omega
  have ev : a+1 = p^((a+1).factorization p) := by
    apply even_centre_rigid hp vpos hk (by omega) (by omega) (Nat.ordProj_dvd _ _)
    rw [←pk,u,ej,mul_comm 2,pow_mul]
    ring
  have pos := (Nat.pow_pos hp.pos : 0<p^((a+1).factorization p))
  have sy : b+1=(p^((a+1).factorization p))*p^k := by rw [y,pk,←ev]
  have dep : (a+1)^((a+1).factorization p+k)=(b+1)^((a+1).factorization p) := by
    conv_lhs => lhs; rw [ev]
    rw [sy,←pow_add,Nat.pow_right_comm]
  have square := (dependent_classification (i:=1) (by omega : 0<a) lt left.symm.subset
    right.symm.subset (by decide) (Or.inr vpos.ne') dep).1
  have e := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
    (y.symm.trans (square.trans (sq _)))
  have f := Nat.le_mul_of_pos_right (a+2) (show 0<1+p^j by omega)
  have bnd := Nat.le_mul_of_pos_left ((a+2)*(1+p^j)) (show 0<a by omega)
  omega

#print axioms odd_gap_ne
end ErdosWoods.Three.Benelux.Descent
