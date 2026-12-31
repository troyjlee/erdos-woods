import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cubic obstruction for the normalized multiplier

After removing the square of the p-part of the smaller center, a sum
of two cubes would have a divisor strictly between s and the neutral
prime q. There is no such divisor of s q².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Concentration

theorem no_cube_sum {a b q s : ℕ} (hq : q.Prime) (sp : 0<s) (far : 2*s<q)
    (eq : 2*(a^3+b^3)=s*q^2) : False := by
  have up : 0<a+b := by
    by_contra! h
    rw [show a=0 by omega,show b=0 by omega] at eq
    have := Nat.mul_pos sp (Nat.pow_pos hq.pos : 0<q^2)
    omega
  have bot : s<a+b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
    have z := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left far (by decide : 2≠0)) sp
    linarith only [eq,z,Nat.zero_le (s^3),Nat.zero_le (a^2*b),Nat.zero_le (a*b^2)]
  have top : a+b<q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
    have c : 2*a*b ≤ a^2+b^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
    have z := Nat.mul_lt_mul_of_pos_right far (Nat.pow_pos hq.pos : 0<q^2)
    linarith only [eq,z,Nat.mul_le_mul_left (a+b) c]
  have d : a+b∣a^3+b^3 := by
    have t : a^3+b^3+(a+b)*(a*b)=(a+b)*(a^2+b^2) := by ring
    exact (Nat.dvd_add_iff_left (dvd_mul_right (a+b) (a*b))).mpr
      (by rw [t];exact dvd_mul_right _ _)
  have co := hq.coprime_iff_not_dvd.mpr (fun h => top.not_ge (Nat.le_of_dvd up h))
  have v := dvd_mul_of_dvd_right d 2
  rw [eq] at v
  exact bot.not_ge (Nat.le_of_dvd sp (co.symm.pow_right 2 |>.dvd_of_dvd_mul_right v))

theorem cofactor_cube {p e q j s X k t : ℕ} (pp : 0<p) (hq : q.Prime)
    (center : X=p^e*q) (gap : 2*p^j+(s-2)=s*X^2) (far : 2*s<q)
    (idx : j=2*e+3*k) (norm : s=2+2*(p^e)^2*t^3) : False := by
  have h : s-2=2*(p^e)^2*t^3 := by omega
  apply no_cube_sum (a:=p^k) (b:=t) hq (by omega : 0<s) far
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pow_pos pp) : 0<(p^e)^2)
  rw [h,idx,pow_add,mul_comm 2 e,mul_comm 3 k,pow_mul,pow_mul,center,mul_pow] at gap
  linarith only [gap]

#print axioms cofactor_cube
end ErdosWoods.Three.Benelux.Concentration
