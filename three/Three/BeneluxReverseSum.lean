import Three.BeneluxFourthReverse

/-!
# Reverse weights under three fourth-power divisibilities

A reverse hypothesis X^(4i) ∣ Y^(n+i) earns weight i. The sum of
these weights is less than 125n/462 for even y and 25n/99 for odd y.
We work with integer powers throughout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2850
namespace ErdosWoods.Three.Benelux.Fourths

private theorem linear {x y a b n : ℕ} (high : 2^56 < y)
    (up : y^29 < x^50)
    (low : x^a*y^b < ((if 2 ∣ y then 2 else 1)*y)^n) :
    56*(29*a+50*b) < (if 2 ∣ y then 2850 else 2800)*n := by
  have p : 0 < y := by omega
  let L := if 2 ∣ y then 2 else 1
  let K := if 2 ∣ y then 2850 else 2800
  have cost : (L*y)^2800 ≤ y^K := by
    unfold L K
    split
    · calc
        _ = (2^56)^50*y^2800 := by rw [mul_pow,←pow_mul]
        _ ≤ y^50*y^2800 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high.le _)
        _ = _ := by rw [←pow_add]
    · simp
  have h : y^(29*a+50*b) < ((L*y)^n)^50 := by
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left low (show 50 ≠ 0 by decide))
    rw [pow_add,pow_mul,pow_mul, mul_pow, Nat.pow_right_comm x a 50,
      Nat.pow_right_comm y b 50]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left up.le _)
  have result : y^(56*(29*a+50*b)) < y^(K*n) := by
    calc
      _ = (y^(29*a+50*b))^56 := by rw [←pow_mul,mul_comm 56]
      _ < (((L*y)^n)^50)^56 := Nat.pow_lt_pow_left h (by decide)
      _ = ((L*y)^2800)^n := by rw [←pow_mul,Nat.pow_right_comm _ n (50*56)]
      _ ≤ (y^K)^n := Nat.pow_le_pow_left cost _
      _ = _ := (pow_mul _ _ _).symm
  exact lt_of_not_ge fun g => result.not_ge (Nat.pow_le_pow_right p g)

private theorem term {X Y n i : ℕ} (h : 3*i ≤ n)
    (a : Y ∣ X^4) (d : X^(4*i) ∣ Y^(n+i)) :
    X^(12*i)*Y^(n-3*i) ∣ (X.gcd Y)^(4*n) := by
  apply joint_dvd (by omega) (by omega)
  · have e := pow_dvd_pow_of_dvd d 3
    rwa [←pow_mul,←pow_mul,show 4*i*3 = 12*i by omega,
      show (n+i)*3 = 4*n-(n-3*i) by omega] at e
  · have e := pow_dvd_pow_of_dvd a (n-3*i)
    rwa [←pow_mul,show 4*(n-3*i) = 4*n-12*i by omega] at e

theorem reverse_sum {x y i j k n : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^56 < y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4)
    (hn : 0 < n) (hi : 3*i ≤ n) (hj : 3*j ≤ n) (hk : 3*k ≤ n)
    (d : x^(4*i) ∣ y^(n+i)) (e : (x+1)^(4*j) ∣ (y+1)^(n+j))
    (f : (x+2)^(4*k) ∣ (y+2)^(n+k)) :
    462*(i+j+k) < 125*n ∧ (¬2 ∣ y → 99*(i+j+k) < 25*n) := by
  have low := joint_height hx lt (by omega : 0 < 4*n) (term hi a d) (term hj b e) (term hk c f)
  have bound := linear high (compare_powers high a b c) low
  split at bound <;> omega

#print axioms reverse_sum
end ErdosWoods.Three.Benelux.Fourths
