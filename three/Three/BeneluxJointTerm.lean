import Three.BeneluxJoint

/-!
# Using two rational exponents at a single position

For the smaller and larger entries X and Y, suppose Y^b divides X^e
and X^a divides Y^f. The powers below are chosen so that each
divisibility is used exactly once after scaling.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Joint

theorem powers {X Y a b e f : ℕ} (be : b ≤ e) (af : a ≤ f)
    (forward : Y^b ∣ X^e) (reverse : X^a ∣ Y^f) :
    X^(a*(e-b))*Y^(b*(f-a)) ∣ (X.gcd Y)^(e*f-a*b) := by
  have h₁ : a*(e-b)+e*(f-a) = e*f-a*b := by
    apply Nat.eq_sub_of_add_eq
    calc
      _ = a*((e-b)+b)+e*(f-a) := by rw [mul_add]; ac_rfl
      _ = e*f := by rw [Nat.sub_add_cancel be,mul_comm a e,←mul_add,Nat.add_sub_of_le af]
  have h₂ : b*(f-a)+f*(e-b) = e*f-a*b := by
    apply Nat.eq_sub_of_add_eq
    calc
      _ = b*((f-a)+a)+f*(e-b) := by rw [mul_add,mul_comm b a,add_right_comm]
      _ = e*f := by rw [Nat.sub_add_cancel af,mul_comm b f,←mul_add,Nat.add_sub_of_le be,mul_comm]
  apply joint_dvd (by omega) (by omega)
  · rw [←h₂,Nat.add_sub_cancel_left,pow_mul,pow_mul]
    exact pow_dvd_pow_of_dvd reverse _
  · rw [←h₁,Nat.add_sub_cancel_left,pow_mul,pow_mul]
    exact pow_dvd_pow_of_dvd forward _

theorem term {x y i u v a b e f : ℕ} (hx : 0 < x) (low : y^u ≤ x^v)
    (be : b ≤ e) (af : a ≤ f)
    (forward : (y+i)^b ∣ (x+i)^e) (reverse : (x+i)^a ∣ (y+i)^f) :
    y^(u*(a*(e-b))+v*(b*(f-a))) ≤ ((x+i).gcd (y+i))^(v*(e*f-a*b)) := by
  have h := Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega : 0 < x+i)))
    (powers be af forward reverse)
  calc
    _ = (y^u)^(a*(e-b))*(y^v)^(b*(f-a)) := by rw [pow_add,pow_mul y u,pow_mul y v]
    _ ≤ ((x+i)^v)^(a*(e-b))*((y+i)^v)^(b*(f-a)) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (low.trans (Nat.pow_le_pow_left (by omega) _)) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
    _ = ((x+i)^(a*(e-b))*(y+i)^(b*(f-a)))^v := by
      rw [mul_pow,Nat.pow_right_comm (x+i) v,Nat.pow_right_comm (y+i) v]
    _ ≤ _ := by rw [mul_comm v,pow_mul ((x+i).gcd (y+i))]; exact Nat.pow_le_pow_left h _

theorem slope {x y h j k L : ℕ} (high : 2^L ≤ y) (upper : y^h ≤ 2^j*x^k)
    (le : j ≤ h*L) : y^(h*L-j) ≤ x^(k*L) := by
  have py := lt_of_lt_of_le (by positivity : 0 < 2^L) high
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=j) py)
  calc
    y^j*y^(h*L-j) = (y^h)^L := by rw [←pow_add,Nat.add_sub_of_le le,pow_mul]
    _ ≤ (2^j*x^k)^L := Nat.pow_le_pow_left upper _
    _ = (2^L)^j*x^(k*L) := by rw [mul_pow,Nat.pow_right_comm (2:ℕ),pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)

#print axioms powers
end ErdosWoods.Three.Benelux.Joint
