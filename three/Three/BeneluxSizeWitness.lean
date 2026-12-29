import Three.BeneluxFirstProduct
import Three.BeneluxTripleLoss

/-!
# Explicit witnesses for the first size test

The classical square family satisfies both original odd-part tests,
with the same order (1,0). For general pairs, simultaneous weighted
powers imply bounds in terms of the full column gcds.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced
open Shared

theorem classical_value {a b t : ℕ} (ha : 0 < a) (lt : a < b)
    (sq : b+1 = (a+1)^2) (dy : a+2 = 2^t) :
    first a b = a/2 ∧ oddGcd a b = a/2 ∧ oddGcd (a+1) (b+1) = a+1 := by
  obtain ⟨row,diff⟩ := Dependent.square_gap sq
  have big : 2 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 1 by omega)
    omega
  have four : 4 ∣ a+2 := by rw [dy]; exact pow_dvd_pow 2 big
  have two : 2 ∣ a := by omega
  have val : a.factorization 2 = 1 := by
    have lo := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) ha.ne').mp
      (by simpa using two)
    have hi := mt (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) ha.ne').mpr (by omega)
    omega
  have g := Nat.gcd_eq_left (show a ∣ b from ⟨_,row⟩)
  have h := Nat.gcd_eq_left (show a+1 ∣ b+1 by rw [sq];exact dvd_pow_self _ (by decide))
  have d : gap a b = 1 := by
    unfold gap
    rw [g,h,diff,Nat.div_self (by positivity)]
  have l : unused a b = a / 2 := by
    unfold unused used high
    rw [g,row,Nat.mul_div_cancel_left _ ha,Nat.gcd_self_add_left,Nat.gcd_eq_left two]
  have r : unused (a+1) (b+1) = 1 := by
    unfold unused used high
    rw [h,sq,pow_two,Nat.mul_div_cancel_left _ (by omega),Nat.gcd_self,Nat.div_self (by omega)]
  rw [first_exact ha lt,d,l,r]
  unfold oddGcd
  rw [g,h,val,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a+1 by omega)]
  simp

theorem dependent_size {a b i m n : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (hi : i < 2) (nz : m ≠ 0 ∨ n ≠ 0) (eq : (a+i)^m = (b+i)^n) :
    (upper_form a b 1 0).natAbs ≤ oddGcd a b ^ 2 ∧
    (lower_form a b 1 0).natAbs ≤ oddGcd (a+1) (b+1)^2 := by
  obtain ⟨sq,⟨t,dy⟩,_⟩ := dependent_classification ha lt left.symm.subset right.symm.subset hi nz eq
  obtain ⟨f,l,r⟩ := classical_value ha lt sq dy
  rw [first_lower,←show first a b = (upper_form a b 1 0).natAbs from rfl,f,l,r]
  exact ⟨Nat.le_self_pow (by decide) _,(show a/2 ≤ a+1 by omega).trans
    (Nat.le_self_pow (by decide) _)⟩

#print axioms classical_value
#print axioms dependent_size

private theorem twice_power {a b i n : ℕ} (ha : 0 < a) (hi : 2*i ≤ n)
    (cap : b^i ∣ a^n) : b^(2*i) ≤ ((a^2).gcd b)^n := by
  apply weighted_gcd (by positivity) hi
  rw [mul_comm 2 i,pow_mul,←pow_mul a, mul_comm 2 n,pow_mul]
  exact pow_dvd_pow_of_dvd cap 2

theorem size_power {a b i j n : ℕ} (ha : 0 < a) (lt : a < b) (hn : 0 < n)
    (hi : 2*i ≤ n) (hj : 2*j ≤ n)
    (left : b^i ∣ a^n) (right : (b+1)^j ∣ (a+1)^n) :
    first a b ^ n < b^(2*(n-i-j)) := by
  have hb := ha.trans lt
  have l := twice_power ha hi left
  have r := twice_power (by omega) hj right
  have le := Nat.mul_le_mul l ((Nat.pow_le_pow_left (Nat.le_succ b) _).trans r)
  apply Nat.lt_of_mul_lt_mul_left (a:=b^(2*i)*b^(2*j))
  calc
    _ ≤ (((a^2).gcd b)^n * (((a+1)^2).gcd (b+1))^n) * first a b^n :=
      Nat.mul_le_mul_right _ le
    _ = (b-a)^(2*n) := by rw [←mul_pow,←mul_pow,first_mul lt,pow_mul]
    _ < b^(2*n) := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = _ := by rw [←pow_add,←pow_add,show 2*i+2*j+2*(n-i-j)=2*n by omega]

theorem size_weighted {a b i j n : ℕ} (ha : 0 < a) (lt : a < b) (hn : 0 < n)
    (hi : 2*i ≤ n) (hj : 2*j ≤ n)
    (left : b^i ∣ a^n) (right : (b+1)^j ∣ (a+1)^n) :
    (n ≤ 2*i+j → first a b < (a.gcd b)^2) ∧
    (n ≤ i+2*j → first a b < ((a+1).gcd (b+1))^2) := by
  have h := size_power ha lt hn hi hj left right
  have hb := ha.trans lt
  constructor
  · intro w
    apply (Nat.pow_lt_pow_iff_left hn.ne').mp
    rw [←pow_mul, mul_comm 2 n, pow_mul]
    exact h.trans_le ((Nat.pow_le_pow_right hb (by omega : 2*(n-i-j) ≤ i*2)).trans
      (by rw [pow_mul];exact Nat.pow_le_pow_left (weighted_gcd ha (by omega) left) _))
  intro w
  apply (Nat.pow_lt_pow_iff_left hn.ne').mp
  rw [←pow_mul, mul_comm 2 n, pow_mul]
  exact h.trans_le ((Nat.pow_le_pow_right hb (by omega : 2*(n-i-j) ≤ j*2)).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.le_succ b) j).trans
      (weighted_gcd (by omega) (by omega) right)) _))

#print axioms size_power
#print axioms size_weighted

end ErdosWoods.Three.Benelux.Reduced
