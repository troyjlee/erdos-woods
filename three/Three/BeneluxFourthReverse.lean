import Three.BeneluxJoint
import Three.BeneluxFourthHeight

/-!
# Combining fourth powers with reverse powers

Throughout X < Y are corresponding entries. When Y divides X⁴
and X divides Y³ the combined divisor X³Y² divides gcd(X,Y)¹¹.
The resulting lower bound contradicts the second difference
once the larger start reaches 2^53.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Fourths

theorem reverse_cubes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4)
    (d : x ∣ y^3) (e : x+1 ∣ (y+1)^3) (f : x+2 ∣ (y+2)^3) :
    y < 2^53 := by
  by_contra! high
  have lower : x^9*y^6 < (2*y)^11 := by
    have gap := joint_height hx lt (by decide : 0 < 4*3-1)
      (joint_power (by decide) (by decide) a d)
      (joint_power (by decide) (by decide) b e)
      (joint_power (by decide) (by decide) c f)
    exact gap.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_right y (by split <;> decide)) _)
  have lo : x^9 < 2^11*y^5 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=y^6)
    exact lower.trans_eq (by rw [mul_pow, mul_assoc, ←pow_add])
  have up := start (by omega) a b c
  have clash : y^27 < (46^9*2^55)*y^25 := by
    calc
      _ = (y^3)^9 := by rw [←pow_mul]
      _ < (46*x^5)^9 := Nat.pow_lt_pow_left up (by decide)
      _ = 46^9*(x^9)^5 := by rw [mul_pow, ←pow_mul, ←pow_mul]
      _ ≤ 46^9*(2^11*y^5)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo.le 5)
      _ = _ := by rw [mul_pow, ←pow_mul, ←pow_mul, mul_assoc]
  rw [show y^27 = y^2*y^25 by rw [←pow_add]] at clash
  exact (Nat.lt_of_mul_lt_mul_right clash).not_ge
    ((by decide : 46^9*2^55 ≤ ((2:ℕ)^53)^2).trans (Nat.pow_le_pow_left high 2))

/-- The larger start cannot exceed the 50/29 power of the smaller. -/
theorem compare_powers {x y : ℕ} (high : 2^56 < y) (a : y ∣ x^4)
    (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    y^29 < x^50 := by
  have h := start (by omega) a b c
  apply Nat.lt_of_mul_lt_mul_left (a:=y)
  calc
    _ = (y^3)^10 := by rw [←pow_mul];exact (pow_succ' y 29).symm
    _ < (46*x^5)^10 := Nat.pow_lt_pow_left h (by decide)
    _ = 46^10*x^50 := by rw [mul_pow,←pow_mul]
    _ ≤ y*x^50 := Nat.mul_le_mul_right _ (by omega)

#print axioms reverse_cubes
#print axioms compare_powers
end ErdosWoods.Three.Benelux.Fourths
