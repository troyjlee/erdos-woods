import Match.Endpoint
import Match.EdgeMiddle

/-!
# Ninth powers at the separate endpoints

Suppressing u²s⁵ improves the height at which both endpoint exclusions
apply. The two constant terms at u = 0 have a Bézout certificate with
a 394-bit integer on its right-hand side.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1500

namespace ErdosWoods.Three
open Benelux.Shared

namespace Edge.Nine

private theorem monomial {X s : ℕ} (high : 2^394 ≤ X) (lo : 2^66 ≤ s)
    (lim : s^5 ≤ 2^155*X^3)
    (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 7) (deg : 5*i+3*j ≤ 24) :
    2^66 * X^i * s^j ≤ (s*X^2)^2 := by
  have xp : 0 < X := by omega
  have sp : 0 < s := by omega
  by_cases small : j < 2
  · calc
      _ = X^i * (2^66 * s^j) := by ring
      _ ≤ X^4 * (s * s^1) := Nat.mul_le_mul (Nat.pow_le_pow_right xp hi)
        (Nat.mul_le_mul lo (Nat.pow_le_pow_right sp (by omega)))
      _ = _ := by ring
  let k := j-2
  have hj' : j = k+2 := by unfold k; omega
  have hk : 5*i+3*k ≤ 18 := by omega
  have h : 2^66 * X^i * s^k ≤ X^4 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = 2^330 * (s^5)^k * X^(5*i) := by
        rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
        rw [Nat.mul_comm i, Nat.mul_comm k]
        ac_rfl
      _ ≤ 2^330 * (2^155*X^3)^k * X^(5*i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim k))
      _ = 2^(330+155*k) * X^(5*i+3*k) := by
        rw [mul_pow (2^155), pow_add, pow_mul 2 155, pow_add, pow_mul X 3]
        ac_rfl
      _ ≤ (2^394)^(20-(5*i+3*k)) * X^(5*i+3*k) := by
        apply Nat.mul_le_mul_right
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have hkk : k ≤ 5 := by omega
        interval_cases k <;> omega
      _ ≤ X^(20-(5*i+3*k)) * X^(5*i+3*k) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)
      _ = (X^4)^5 := by rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul]
  rw [hj',pow_add]
  linarith only [Nat.mul_le_mul_right (s^2) h]

theorem impossible {u : ℤ} {X s U : ℕ} (high : 2^394 ≤ X) (size : u.natAbs = X)
    (pos : 0 < s) (lim : s^5 ≤ 2^155*X^3)
    (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^8) : False := by
  have low := modulus_lower (by omega) size eq
  have lo : 2^66 ≤ s := by
    have dvd := modulus_upper eq (cap.trans (pow_dvd_pow _ (by decide : 8 ≤ 9)))
    by_contra! small
    have hd := Nat.le_of_dvd (by positivity) dvd
    have hU := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (show s+1 ≤ 2^66 by omega)) 9
    have cmp : 4*(2*2^66)^9 < (2^394)^2 := by decide
    have hX : X^2 ≤ s*X^2 := Nat.le_mul_of_pos_left _ pos
    have := Nat.pow_le_pow_left high 2
    omega
  have xp : 0 < X := by omega
  have up : 0 < U := by
    have : 0 < s*X^2 := by positivity
    omega
  apply no_small_pair eq cap (by rw [size];exact high) (by positivity)
  intro i j hi hj deg
  have h := monomial high lo lim i j hi hj deg
  have b : 2^62*X^i*s^j ≤ U^2 := by linarith only [h,Nat.pow_le_pow_left low 2]
  have hs : |u| = (X:ℤ) := by rw [← Int.natCast_natAbs, size]
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, hs, abs_of_nonneg (by decide : (0:ℤ) ≤ 2),
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast b

end Edge.Nine

theorem endpoint_nine {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) (high : 2^394 ≤ x+1) :
    (¬ y ∣ x^9) ∧ (¬ y+2 ∣ (x+2)^9) := by
  have l : x ∣ y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lim := multiplier_bound (by omega) same gap
  have h : (2:ℤ)*y - 2*x = x*((x:ℤ)+1)*(x+2)*s := by
    zify [lt.le] at gap
    linarith only [gap]
  constructor
  · intro d
    obtain ⟨U,e⟩ := l
    have dvd : U ∣ x^8 := by
      rw [e,pow_succ' x 8] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Nine.impossible (u := (x:ℤ)+1) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
      linarith only [h,e]
    · rw [add_sub_cancel_right]
      exact_mod_cast dvd
    · rw [← Nat.cast_succ,Int.natAbs_natCast]
  · intro d
    obtain ⟨U,e⟩ := r
    have dvd : U ∣ (x+2)^8 := by
      rw [e,pow_succ' (x+2) 8] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Nine.impossible (u := -((x:ℤ)+1)) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ)+2 ≠ 0 by omega)
      linarith only [h,e]
    · rw [show -((x:ℤ)+1)-1 = -((x:ℤ)+2) by ring,
        show (-((x:ℤ)+2))^8 = ((x:ℤ)+2)^8 by ring]
      exact_mod_cast dvd
    · rw [Int.natAbs_neg]
      rw [← Nat.cast_succ,Int.natAbs_natCast]

#print axioms endpoint_nine
end ErdosWoods.Three
