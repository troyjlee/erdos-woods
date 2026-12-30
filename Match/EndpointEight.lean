import Match.Endpoint

/-!
# Eighth powers at smaller heights

The two order-one interpolation polynomials are chosen so that the
first has no fourth power of s. Its vanishing forces s² < X. This makes
the second polynomial small, but their two leading pairs are incompatible.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ErdosWoods.Three
open Benelux.Shared

namespace Edge.Eight

private def first (u s : ℤ) : ℤ :=
  19264 - 4568*u + 508*u^2 - 24942*s + 25812*u*s + 769*s^2 - 15039*u*s^2 + 64*s^3

private def second (u s : ℤ) : ℤ :=
  6134 - 1190*u + 106*u^2 - 12467*s + 9801*u*s + 1030*s^2 - 8586*u*s^2 + 176*s^3 + 16*s^4

private theorem jet_dvd {u s U P : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^7)
    (jet : ∃ a b : ℤ, (u*(u+1))^4 * P = (u-1)^7*a + (2+s*u*(u+1))*b) :
    U ∣ 16*P := by
  obtain ⟨a,b,h⟩ := jet
  obtain ⟨k,hk⟩ := cap
  rw [← eq,hk] at h
  have cop : IsCoprime U (U-1) := ⟨1,-1,by ring⟩
  apply (cop.pow_right (n := 4)).dvd_of_dvd_mul_left
  refine ⟨s^4 * (k*a + 2*b), ?_⟩
  have st : 2*(U-1) = s*(u*(u+1)) := by linarith only [eq]
  rw [show (U-1)^4 * (16*P) = (2*(U-1))^4*P by ring, st, mul_pow, mul_assoc, h]
  ring

private theorem first_dvd {u s U : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^7) :
    U ∣ 16 * first u s := by
  apply jet_dvd eq cap
  refine ⟨2040 + 4076*(u-1) + 2544*(u-1)^2 + 508*(u-1)^3,
    256*u - 1282*u^2 + 2060*u^3 + 9604*u^4 + 32688*u^5 + 52494*u^6 + 25812*u^7 +
    (-128*u^2 + 513*u^3 - 12860*u^4 - 42810*u^5 - 44348*u^6 - 15039*u^7)*s +
    (64*u^3 + 192*u^4 + 192*u^5 + 64*u^6)*s^2, ?_⟩
  unfold first
  ring

private theorem second_dvd {u s U : ℤ} (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^7) :
    U ∣ 16 * second u s := by
  apply jet_dvd eq cap
  refine ⟨-558 - 114*(u-1) + 294*(u-1)^2 + 106*(u-1)^3,
    -128 + 704*u - 1356*u^2 + 585*u^3 + 4684*u^4 + 9174*u^5 + 16936*u^6 + 9801*u^7 +
    (64*u - 288*u^2 + 326*u^3 - 5848*u^4 - 22668*u^5 - 24728*u^6 - 8586*u^7)*s +
    (-32*u^2 + 112*u^3 + 496*u^4 + 528*u^5 + 176*u^6)*s^2 +
    (16*u^3 + 48*u^4 + 48*u^5 + 16*u^6)*s^3, ?_⟩
  unfold second
  ring

private theorem vanish {P U : ℤ} (dvd : U ∣ 16*P) (low : -U < 16*P ∧ 16*P < U) :
    P = 0 := by
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    have lt : |16*P| < |U| := (abs_lt.mpr low).trans_le (le_abs_self _)
    exact_mod_cast (show ((16*P).natAbs:ℤ) < U.natAbs by
      simpa only [Int.natCast_natAbs] using lt))
  exact (mul_eq_zero.mp h).resolve_left (by decide)

private theorem incompatible {X s u U : ℤ} (sign : u = X ∨ u = -X)
    (lo : 2^20 ≤ s) (big : 2^20 * s ≤ X) (size : s*X^2 ≤ 4*U)
    (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^7) : False := by
  have s₁ : 1 ≤ s := by omega
  have x₁ : s ≤ X := by omega
  have xs : X ≤ X*s := by nlinarith
  have ss : s^2 ≤ X*s := by nlinarith
  have sx : 2^20 * (X*s) ≤ X*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ X*s by omega)]
  have xx : 2^20 * X^2 ≤ s*X^2 := by
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg X)]
  have sx' : 2^20 * (X*s^2) ≤ s*X^2 := by
    linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ X*s by omega)]
  have cube : 2^20 * s^3 ≤ X*s^2 := by
    linarith only [mul_le_mul_of_nonneg_right big (sq_nonneg s)]
  have px := sq_nonneg X
  have ps := sq_nonneg s
  have pc : 0 ≤ s^3 := by positivity
  have pf : 0 ≤ s^4 := by positivity
  have a : first u s = 0 := by
    apply vanish (first_dvd eq cap)
    unfold first
    rcases sign with rfl|rfl <;> constructor <;> linarith
  unfold first at a
  have sharp : s^2 ≤ X := by
    by_contra! h
    have xx' : X^2 < X*s^2 := by nlinarith
    rcases sign with rfl|rfl <;> linarith
  have fourth : s^4 ≤ X^2 := by nlinarith [sq_nonneg (X-s^2)]
  have b : second u s = 0 := by
    apply vanish (second_dvd eq cap)
    unfold second
    rcases sign with rfl|rfl <;> constructor <;> linarith
  unfold second at b
  have fourth' : s^4 ≤ X*s^2 := by nlinarith
  rcases sign with rfl|rfl <;> linarith

theorem impossible {u : ℤ} {X s U : ℕ} (high : 2^128 ≤ X) (size : u.natAbs = X)
    (pos : 0 < s) (lim : s^5 ≤ 2^155*X^3)
    (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^7) : False := by
  have low := modulus_lower (by omega) size eq
  have lo : 2^20 ≤ s := by
    have dvd := modulus_upper eq (cap.trans (pow_dvd_pow _ (by decide : 7 ≤ 9)))
    by_contra! small
    have hd := Nat.le_of_dvd (by positivity) dvd
    have hU := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (show s+1 ≤ 2^20 by omega)) 9
    have cmp : 4*(2*2^20)^9 < (2^128)^2 := by decide
    have hX : X^2 ≤ s*X^2 := Nat.le_mul_of_pos_left _ pos
    have := Nat.pow_le_pow_left high 2
    omega
  have big : 2^20*s ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = (2^20)^5*s^5 := by rw [mul_pow]
      _ ≤ (2^20)^5*(2^155*X^3) := Nat.mul_le_mul_left _ lim
      _ = 2^255*X^3 := by ring
      _ ≤ X^2*X^3 := Nat.mul_le_mul_right _
        (le_trans (by decide : 2^255 ≤ (2^128)^2) (Nat.pow_le_pow_left high 2))
      _ = X^5 := by ring
  have hs : |u| = (X:ℤ) := by rw [← Int.natCast_natAbs, size]
  apply incompatible (X := X) _ (by exact_mod_cast lo) (by exact_mod_cast big)
    (by exact_mod_cast low) eq cap
  rcases le_total 0 u with h|h
  · exact .inl ((abs_of_nonneg h).symm.trans hs)
  · rw [abs_of_nonpos h] at hs
    right
    omega

end Edge.Eight

theorem endpoint_eight {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) (high : 2^128 ≤ x+1) :
    (¬ y ∣ x^8) ∧ (¬ y+2 ∣ (x+2)^8) := by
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
    have dvd : U ∣ x^7 := by
      rw [e,pow_succ' x 7] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Eight.impossible (u := (x:ℤ)+1) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
      linarith only [h,e]
    · rw [add_sub_cancel_right]
      exact_mod_cast dvd
    · rw [← Nat.cast_succ,Int.natAbs_natCast]
  · intro d
    obtain ⟨U,e⟩ := r
    have dvd : U ∣ (x+2)^7 := by
      rw [e,pow_succ' (x+2) 7] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Eight.impossible (u := -((x:ℤ)+1)) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ)+2 ≠ 0 by omega)
      linarith only [h,e]
    · rw [show -((x:ℤ)+1)-1 = -((x:ℤ)+2) by ring,
        show (-((x:ℤ)+2))^7 = -((x:ℤ)+2)^7 by ring, dvd_neg]
      exact_mod_cast dvd
    · rw [Int.natAbs_neg]
      rw [← Nat.cast_succ,Int.natAbs_natCast]

#print axioms endpoint_eight
end ErdosWoods.Three
