import Three.BeneluxTripleProduct
import Three.BeneluxTripleSum

/-!
# Combining divisibility in both directions

Write X,Y for corresponding entries. To include X^c Y^d as a divisor
of gcd(X,Y)^n, check two separate divisibilities. On multiplying over
three positions, the product of the gcds is controlled by the gap.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

theorem joint_dvd {X Y n c d : ℕ} (hc : c ≤ n) (hd : d ≤ n)
    (back : X^c ∣ Y^(n-d)) (fwd : Y^d ∣ X^(n-c)) :
    X^c*Y^d ∣ (X.gcd Y)^n := by
  rw [← Nat.pow_gcd_pow]
  apply Nat.dvd_gcd
  · have e := Nat.mul_dvd_mul_left (X^c) fwd
    rwa [←pow_add, Nat.add_sub_of_le hc] at e
  · have e := Nat.mul_dvd_mul_right back (Y^d)
    rwa [←pow_add, Nat.sub_add_cancel hd] at e

/-- If Y divides X^e and X divides Y^f, one can take
c=e−1, d=f−1 and n=ef−1. -/
theorem joint_power {X Y e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (fwd : Y ∣ X^e) (back : X ∣ Y^f) :
    X^(e-1)*Y^(f-1) ∣ (X.gcd Y)^(e*f-1) := by
  have E : e ≤ e*f := Nat.le_mul_of_pos_right _ hf
  have F : f ≤ e*f := Nat.le_mul_of_pos_left _ he
  apply joint_dvd (by omega) (by omega)
  · have h := pow_dvd_pow_of_dvd back (e-1)
    rwa [←pow_mul, Nat.mul_sub, mul_one, mul_comm f e, show e*f-f = e*f-1-(f-1) by omega] at h
  · have h := pow_dvd_pow_of_dvd fwd (f-1)
    rwa [←pow_mul, Nat.mul_sub, mul_one, show e*f-e = e*f-1-(e-1) by omega] at h

/-- The product divides the parity-adjusted gap to the same power. -/
theorem joint_gap {x y n a b c i j k : ℕ}
    (l : x^a*y^i ∣ (x.gcd y)^n)
    (m : (x+1)^b*(y+1)^j ∣ ((x+1).gcd (y+1))^n)
    (r : (x+2)^c*(y+2)^k ∣ ((x+2).gcd (y+2))^n) :
    x^a*y^i * ((x+1)^b*(y+1)^j) * ((x+2)^c*(y+2)^k) ∣
      ((if 2 ∣ y then 2 else 1)*(y-x))^n := by
  have h := pow_dvd_pow_of_dvd (triple_product_dvd x y) n
  rw [mul_pow, mul_pow] at h
  exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul l m) r).trans h

/-- A height estimate for arbitrary choices of the two weights in
each position. No prime support hypothesis is required. -/
theorem joint_height {x y n a b c i j k : ℕ}
    (hx : 0 < x) (lt : x < y) (hn : 0 < n)
    (l : x^a*y^i ∣ (x.gcd y)^n)
    (m : (x+1)^b*(y+1)^j ∣ ((x+1).gcd (y+1))^n)
    (r : (x+2)^c*(y+2)^k ∣ ((x+2).gcd (y+2))^n) :
    x^(a+b+c)*y^(i+j+k) < ((if 2 ∣ y then 2 else 1)*y)^n := by
  let L := if 2 ∣ y then 2 else 1
  have hL : 0 < L := by unfold L; split <;> decide
  have p := Nat.mul_pos hL (Nat.sub_pos_of_lt lt)
  calc
    _ = x^a*y^i * (x^b*y^j) * (x^c*y^k) := by simp only [pow_add]; ring
    _ ≤ x^a*y^i * ((x+1)^b*(y+1)^j) * ((x+2)^c*(y+2)^k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)))
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
    _ ≤ (L*(y-x))^n := Nat.le_of_dvd (Nat.pow_pos p) (joint_gap l m r)
    _ < (L*y)^n := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (by omega) hL) hn.ne'

#print axioms joint_power
#print axioms joint_height
end ErdosWoods.Three.Benelux
