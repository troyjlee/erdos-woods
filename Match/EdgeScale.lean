import Match.EdgeBounds

/-!
# The interpolation range for a single endpoint

With X = |u|, the endpoint quotient U satisfies 4U ≥ sX². The cap
U ∣ (u−1)⁹ places U below (2s+2)⁹, so s must grow with X. At the other
end, s⁵ ≤ 2¹⁵⁵ X³ and X ≥ 2⁹⁰⁵ imply 2⁸⁸ s³ ≤ X². These two facts
control the common monomials. According to whether 2⁸⁸ X ≤ s², we
also control u⁵ or us⁷, giving two polynomials that must both vanish.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 3000

namespace ErdosWoods.Three.Edge

variable {u : ℤ} {X s U : ℕ}

theorem modulus_lower (hx : 2 ≤ X) (size : u.natAbs = X)
    (eq : 2*(U:ℤ) = 2+s*u*(u+1)) : s * X^2 ≤ 4*U := by
  have hs : |u| = (X:ℤ) := by rw [← Int.natCast_natAbs, size]
  have h₂ : (X:ℤ)^2 = u^2 := by rw [← hs, sq_abs]
  have hi : 2 ≤ (X:ℤ) := by exact_mod_cast hx
  have low := neg_le_abs u
  rw [hs] at low
  have aux : (X:ℤ)^2 ≤ 2*u*(u+1) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left aux (Int.natCast_nonneg s)
  exact_mod_cast (show (s:ℤ)*X^2 ≤ 4*U by linarith only [eq,hh])

theorem modulus_upper (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^9) :
    U ∣ (2*(s+1))^9 := by
  have h : 2*((s:ℤ)+1) ≡ (-(s:ℤ)*(u+2))*(u-1) [ZMOD (U:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-2, by linarith only [eq]⟩
  have q := h.pow 9
  rw [mul_pow _ (u-1)] at q
  exact_mod_cast Int.modEq_zero_iff_dvd.mp
    (q.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right cap _)))

private theorem monomials (high : 2^905 ≤ X) (lo : 2^88 ≤ s)
    (lim : s^5 ≤ 2^155*X^3) :
    (∀ i j : ℕ, i ≤ 4 → 5*i+3*j < 26 → 2^88 * X^i * s^j ≤ (s*X^2)^2) ∧
    (2^88 * X^5 * s^0 ≤ (s*X^2)^2 ∨ 2^88 * X^1 * s^7 ≤ (s*X^2)^2) := by
  have hs : 1 ≤ s := by omega
  have one : 2^88 * s ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ ≤ (2^88)^5 * (2^155 * X^3) := by rw [mul_pow]; gcongr
      _ = 2^595 * X^3 := by ring
      _ ≤ X^2 * X^3 := by
        have h₀ : 2^595 ≤ X := le_trans (by decide) high
        exact Nat.mul_le_mul_right _ (h₀.trans (show X ≤ X^2 by simpa using Nat.pow_le_pow_right (show 1 ≤ X by omega) (by decide : 1 ≤ 2)))
      _ = X^5 := by ring
  have three : 2^88 * s^3 ≤ X^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = (2^88)^5 * (s^5)^3 := by ring
      _ ≤ (2^88)^5 * (2^155*X^3)^3 := by gcongr
      _ = 2^905 * X^9 := by ring
      _ ≤ X * X^9 := Nat.mul_le_mul_right _ high
      _ = (X^2)^5 := by ring
  constructor
  · intro i j hi hj
    have mono (k : ℕ) (h : j ≤ k) :
        2^88 * X^i * s^j ≤ 2^88 * X^i * s^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs h)
    interval_cases i
    · refine (mono 8 (by omega)).trans ?_
      have h := Nat.pow_le_pow_left three 2
      calc
        _ ≤ (2^88*s^3)^2*s^2 := by
          rw [show 2^88 * X^0 * s^8 = 2^88 * s^8 by ring,
              show (2^88*s^3)^2*s^2 = 2^176*s^8 by ring]
          exact Nat.mul_le_mul_right _ (by decide)
        _ ≤ (X^2)^2*s^2 := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    · refine (mono 6 (by omega)).trans ?_
      have sx : s ≤ X := le_trans (by omega) one
      calc
        _ = (2^88 * s^3) * s * (X*s^2) := by ring
        _ ≤ X^2 * X * (X*s^2) := by gcongr
        _ = _ := by ring
    · refine (mono 5 (by omega)).trans ?_
      linarith only [Nat.mul_le_mul_right (X^2*s^2) three]
    · refine (mono 3 (by omega)).trans ?_
      linarith only [Nat.mul_le_mul_right (X^3*s^2) one]
    · refine (mono 1 (by omega)).trans ?_
      linarith only [Nat.mul_le_mul_right (X^4*s) lo]
  · rcases le_total (2^88*X) (s^2) with big|small
    · left
      linarith only [Nat.mul_le_mul_right (X^4) big]
    · right
      have h : 2^88*s^5 ≤ X^3 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        calc
          _ = (2^88)^2*(s^2)^5 := by ring
          _ ≤ (2^88)^2*(2^88*X)^5 := by gcongr
          _ = 2^616 * X^5 := by ring
          _ ≤ X * X^5 := Nat.mul_le_mul_right _ (le_trans (by decide) high)
          _ = _ := by ring
      linarith only [Nat.mul_le_mul_right (X*s^2) h]

theorem impossible (high : 2^905 ≤ X) (size : u.natAbs = X)
    (pos : 0 < s) (lim : s^5 ≤ 2^155*X^3)
    (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^9) : False := by
  have low := modulus_lower (by omega) size eq
  have xp : 0 < X := by omega
  have up : 0 < U := by
    have : 0 < s*X^2 := by positivity
    omega
  have big : 2^88 ≤ s := by
    by_contra! small
    have hd := Nat.le_of_dvd (by positivity) (modulus_upper eq cap)
    have hU := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (show s+1 ≤ 2^88 by omega)) 9
    have cmp : 4*(2*2^88)^9 < 2^905 := by decide
    have hX : X ≤ s*X^2 := by
      exact (show X ≤ X^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ pos)
    omega
  have fits (i j : ℕ) (h : 2^88*X^i*s^j ≤ (s*X^2)^2) : Fits u s U i j := by
    have b : 2^84*X^i*s^j ≤ U^2 := by linarith only [h,Nat.pow_le_pow_left low 2]
    have hs : |u| = (X:ℤ) := by rw [← Int.natCast_natAbs, size]
    unfold Fits
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, hs, abs_of_nonneg (by decide : (0:ℤ) ≤ 2),
      abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast b
  have valid := monomials high big lim
  have core : Core u s U := fun i j hi hj => fits i j (valid.1 i j hi hj)
  have u₂ : 0 < (U:ℤ)^2 := by positivity
  have hh : 2^612 ≤ u.natAbs := by rw [size]; omega
  have main := basic_zero eq cap u₂ core
  rcases valid.2 with h|h
  · exact large_separate hh main (large_zero eq cap u₂ core (fits _ _ h))
  · exact small_separate hh main (small_zero eq cap u₂ core (fits _ _ h))

end ErdosWoods.Three.Edge
