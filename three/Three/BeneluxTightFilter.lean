import Three.BeneluxTightTrade

/-!
# Charging a forward quotient and its residual together

Given x^z R^w < 2^M y^t and y K ≤ (2x)^e, remove c copies of y K.
A lower comparison y^a ≤ 2^h x^b then pays for the remaining power
of y. The same argument works for a height ceiling by taking b = 0.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2000000
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Tight

private theorem weigh {x y z t M e w R c m K : ℕ} (py : 0 < y) (pos : 0 < R)
    (joint : x^z*R^w < 2^M*y^t) (cap : y*K ≤ (2*x)^e)
    (xle : e*c ≤ z) (yle : c ≤ t) (rle : m*c ≤ w) :
    (K*R^m)^c*x^(z-e*c) < 2^(M+e*c)*y^(t-c) := by
  apply (Nat.mul_lt_mul_left (Nat.pow_pos (n:=c) py)).mp
  calc
    _ = (y*K)^c*(R^(m*c)*x^(z-e*c)) := by rw [mul_pow,mul_pow,←pow_mul];ring
    _ ≤ ((2*x)^e)^c*(R^w*x^(z-e*c)) := Nat.mul_le_mul (Nat.pow_le_pow_left cap _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos rle))
    _ = 2^(e*c)*(x^z*R^w) := by
      rw [←pow_mul,mul_pow, mul_comm (R^w),mul_assoc, ←mul_assoc (x^_),←pow_add,Nat.add_sub_of_le xle]
    _ < 2^(e*c)*(2^M*y^t) := Nat.mul_lt_mul_of_pos_left joint (by positivity)
    _ = _ := by rw [pow_add, mul_left_comm (y^c),←pow_add y,Nat.add_sub_of_le yle]; ac_rfl

private theorem sieve {x y z t M e w R c m K a b h H : ℕ}
    (px : 0 < x) (py : 0 < y) (pos : 0 < R)
    (joint : x^z*R^w < 2^M*y^t) (cap : y*K ≤ (2*x)^e)
    (low : y^a ≤ 2^h*x^b)
    (xle : e*c ≤ z) (yle : c ≤ t) (rle : m*c ≤ w)
    (pa : 0 < a) (pc : 0 < c)
    (order : b*(t-c) ≤ (z-e*c)*a)
    (budget : (M+e*c)*a+h*(t-c) ≤ H*(c*a)) :
    K*R^m < 2^H := by
  have base := weigh py pos joint cap xle yle rle
  apply (Nat.pow_lt_pow_iff_left (Nat.mul_pos pc pa).ne').mp
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (n:=(z-e*c)*a) px)).mp
  calc
    _ = ((K*R^m)^c*x^(z-e*c))^a := by rw [mul_pow _ (x^_),←pow_mul,←pow_mul]
    _ < (2^(M+e*c)*y^(t-c))^a := Nat.pow_lt_pow_left base pa.ne'
    _ = 2^((M+e*c)*a)*(y^a)^(t-c) := by rw [mul_pow,←pow_mul,Nat.pow_right_comm y]
    _ ≤ 2^((M+e*c)*a)*(2^h*x^b)^(t-c) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
    _ = 2^((M+e*c)*a+h*(t-c))*x^(b*(t-c)) := by
      rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
    _ ≤ _ := Nat.mul_le_mul (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) budget)
      (Nat.pow_le_pow_right px order)

theorem filter_square {x y K R : ℕ}
    (px : 0 < x) (py : 0 < y) (pos : 0 < R)
    (joint : x^70258*R^17446 < 2^1413126*y^54326) (cap : y*K ≤ (2*x)^2)
    (low : y^4 ≤ 2^7*x^5) (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) :
    K*R^4 < 2^340 ∨ (K*R^6 < 2^520 ∧ K < 2^180) := by
  rcases split with tall|tall
  · have tiny : y^1 ≤ 2^250*x^0 := by simpa using tall.le
    have h := sieve (c:=35129) (H:=180) (m:=0) px py pos joint cap tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨sieve (c:=2907) px py pos joint cap low
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by simpa only [pow_zero,mul_one] using h⟩
  · exact .inl (sieve (c:=4361) px py pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter_cube {x y L S : ℕ}
    (px : 0 < x) (py : 0 < y) (pos : 0 < S)
    (joint : x^70258*S^11583 < 2^1413126*y^54326) (cap : y*L ≤ (2*x)^3)
    (low : y^4 ≤ 2^7*x^5) (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) :
    L*S^6 < 2^766 ∨ (L*S^9 < 2^1174 ∧ L < 2^400) := by
  rcases split with tall|tall
  · have tiny : y^1 ≤ 2^250*x^0 := by simpa using tall.le
    have h := sieve (c:=23419) (H:=400) (m:=0) px py pos joint cap tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨sieve (c:=1287) px py pos joint cap low
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by simpa only [pow_zero,mul_one] using h⟩
  · exact .inl (sieve (c:=1930) px py pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

#print axioms filter_square
#print axioms filter_cube
end ErdosWoods.Three.Benelux.Tight
