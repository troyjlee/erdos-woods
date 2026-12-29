import Three.BeneluxTightFilter

/-!
# Bounds for the square and cube quotient lists at reverse exponent 42

The three joint exponents are 83, 125 and 293, with least common
multiple 3039875. At smaller heights the cube estimate uses the
sixteenth power of the residual inequality. This retains every copy
of the residual when grouping them in sixteens.
-/

set_option autoImplicit false
set_option exponentiation.threshold 3039875
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Next

theorem filter_square {x y K R : ℕ}
    (px : 0 < x) (py : 0 < y) (pos : 0 < R)
    (joint : x^147513*R^36625 < 2^3039875*y^115796) (cap : y*K ≤ (2*x)^2)
    (low : y^4 ≤ 2^7*x^5) (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) (ceiling : y < 2^649) :
    K < 2^414 ∧ (K*R^5 < 2^434 ∨ (K*R^10 < 2^886 ∧ K < 2^186)) := by
  have floor : y^1 ≤ 2^649*x^0 := by simpa using ceiling.le
  have top := Tight.sieve (c:=73756) (H:=414) (m:=0) px py pos joint cap floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by simpa only [pow_zero,mul_one] using top, ?_⟩
  rcases split with tall|tall
  · have tiny : y^1 ≤ 2^250*x^0 := by simpa using tall.le
    have h := Tight.sieve (c:=73756) (H:=186) (m:=0) px py pos joint cap tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨Tight.sieve (c:=3662) px py pos joint cap low
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by simpa only [pow_zero,mul_one] using h⟩
  · exact .inl (Tight.sieve (c:=7325) px py pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter_cube {x y L S : ℕ}
    (px : 0 < x) (py : 0 < y) (pos : 0 < S)
    (joint : x^147513*S^24319 < 2^3039875*y^115796) (cap : y*L ≤ (2*x)^3)
    (low : y^4 ≤ 2^7*x^5) (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) (ceiling : y < 2^649) :
    L < 2^946 ∧ (L*S^8 < 2^1045 ∨ (L*S^16 < 2^2135 ∧ L < 2^404)) := by
  have floor : y^1 ≤ 2^649*x^0 := by simpa using ceiling.le
  have top := Tight.sieve (c:=49171) (H:=946) (m:=0) px py pos joint cap floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by simpa only [pow_zero,mul_one] using top, ?_⟩
  rcases split with tall|tall
  · have tiny : y^1 ≤ 2^250*x^0 := by simpa using tall.le
    have h := Tight.sieve (c:=49171) (H:=404) (m:=0) px py pos joint cap tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have scaled := Nat.pow_lt_pow_left joint (by decide : 16 ≠ 0)
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at scaled
    exact .inr ⟨Tight.sieve (c:=24319) px py pos scaled cap low
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by simpa only [pow_zero,mul_one] using h⟩
  · exact .inl (Tight.sieve (c:=3039) px py pos joint cap tall
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem small_square {A I r D K : ℕ} (split : A^41 = r*D)
    (eq : K=A*r^2*I) (top : K < 2^414)
    (save : K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186)) :
    A*I ≤ 34 := by
  have pay : (A*I)^83=K*(D*I^41)^2 := by
    rw [mul_pow,show A^83=A*(A^41)^2 by ring,split,eq]
    ring
  apply (Nat.pow_le_pow_iff_left (by decide : 415 ≠ 0)).mp
  rcases save with h|⟨h,b⟩
  · calc
      _ = K^3*(K*(D*I^41)^5)^2 := by rw [show 415=83*5 by decide,pow_mul,pay];ring
      _ ≤ (2^414)^3*(2^434)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left top.le _)
        (Nat.pow_le_pow_left h.le _)
      _ ≤ _ := by decide
  · calc
      _ = K^4*(K*(D*I^41)^10) := by rw [show 415=83*5 by decide,pow_mul,pay];ring
      _ ≤ (2^186)^4*2^886 := Nat.mul_le_mul (Nat.pow_le_pow_left b.le _) h.le
      _ ≤ _ := by decide

theorem small_cube {C J t E L : ℕ} (split : C^41 = t*E)
    (eq : L=C^2*t^3*J) (top : L < 2^946)
    (save : L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) :
    C^2*J ≤ 211^2 := by
  have pay : (C^2*J)^125=L^2*(E^2*J^41)^3 := by
    rw [mul_pow,show (C^2)^125=C^4*(C^41)^6 by ring,split,eq]
    ring
  rcases save with h|⟨h,b⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
    calc
      _ = L^13*(L*(E^2*J^41)^8)^3 := by rw [show 1000=125*8 by decide,pow_mul,pay];ring
      _ ≤ (2^946)^13*(2^1045)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left top.le _)
        (Nat.pow_le_pow_left h.le _)
      _ ≤ _ := by decide
  · apply (Nat.pow_le_pow_iff_left (by decide : 2000 ≠ 0)).mp
    calc
      _ = L^29*(L*(E^2*J^41)^16)^3 := by rw [show 2000=125*16 by decide,pow_mul,pay];ring
      _ ≤ (2^404)^29*(2^2135)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left b.le _)
        (Nat.pow_le_pow_left h.le _)
      _ ≤ _ := by decide

#print axioms filter_square
#print axioms filter_cube
#print axioms small_square
#print axioms small_cube
end ErdosWoods.Three.Benelux.Next
