import Match.EdgeCertificate

/-!
# Upper bounds for the three endpoint polynomials

For a common modulus U², bound the signed monomials after multiplying by
2⁸⁴. This covers the coefficient sums and the denominator 2⁸. The final
two polynomials each require one extra monomial.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ErdosWoods.Three.Edge

def Fits (u s U : ℤ) (i j : ℕ) : Prop :=
  |2^84 * u^i * s^j| ≤ U^2

def Core (u s U : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ 4 → 5*i+3*j < 26 → Fits u s U i j

variable {u s U : ℤ}

private theorem vanishes {P : ℤ} (dvd : U^2 ∣ 2^8 * P)
    (small : -(U^2) < 2^8 * P ∧ 2^8 * P < U^2) : P = 0 := by
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    have lt : |2^8 * P| < |U^2| := by
      rw [abs_of_nonneg (sq_nonneg U)]
      exact abs_lt.mpr small
    exact_mod_cast (show ((2^8 * P).natAbs:ℤ) < (U^2).natAbs by
      simpa only [Int.natCast_natAbs] using lt))
  exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem basic_zero (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^9)
    (up : 0 < U^2) (h : Core u s U) : basic u s = 0 := by
  apply vanishes (basic_dvd eq cap)
  unfold basic
  have pos := up
  constructor <;> linarith only [
    pos,
    abs_le.mp (h 0 0 (by decide) (by decide)),
    abs_le.mp (h 1 0 (by decide) (by decide)),
    abs_le.mp (h 2 0 (by decide) (by decide)),
    abs_le.mp (h 3 0 (by decide) (by decide)),
    abs_le.mp (h 4 0 (by decide) (by decide)),
    abs_le.mp (h 0 1 (by decide) (by decide)),
    abs_le.mp (h 1 1 (by decide) (by decide)),
    abs_le.mp (h 2 1 (by decide) (by decide)),
    abs_le.mp (h 3 1 (by decide) (by decide)),
    abs_le.mp (h 4 1 (by decide) (by decide)),
    abs_le.mp (h 0 2 (by decide) (by decide)),
    abs_le.mp (h 1 2 (by decide) (by decide)),
    abs_le.mp (h 2 2 (by decide) (by decide)),
    abs_le.mp (h 3 2 (by decide) (by decide)),
    abs_le.mp (h 0 3 (by decide) (by decide)),
    abs_le.mp (h 1 3 (by decide) (by decide)),
    abs_le.mp (h 2 3 (by decide) (by decide)),
    abs_le.mp (h 3 3 (by decide) (by decide)),
    abs_le.mp (h 0 4 (by decide) (by decide)),
    abs_le.mp (h 1 4 (by decide) (by decide)),
    abs_le.mp (h 2 4 (by decide) (by decide)),
    abs_le.mp (h 0 5 (by decide) (by decide)),
    abs_le.mp (h 1 5 (by decide) (by decide)),
    abs_le.mp (h 2 5 (by decide) (by decide)),
    abs_le.mp (h 0 6 (by decide) (by decide)),
    abs_le.mp (h 1 6 (by decide) (by decide)),
    abs_le.mp (h 0 7 (by decide) (by decide)),
    abs_le.mp (h 0 8 (by decide) (by decide))]

theorem large_zero (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^9)
    (up : 0 < U^2) (h : Core u s U)
    (extra : Fits u s U 5 0) : large u s = 0 := by
  apply vanishes (large_dvd eq cap)
  unfold large
  have pos := up
  constructor <;> linarith only [
    pos,
    abs_le.mp (h 0 0 (by decide) (by decide)),
    abs_le.mp (h 1 0 (by decide) (by decide)),
    abs_le.mp (h 2 0 (by decide) (by decide)),
    abs_le.mp (h 3 0 (by decide) (by decide)),
    abs_le.mp (h 4 0 (by decide) (by decide)),
    abs_le.mp (h 0 1 (by decide) (by decide)),
    abs_le.mp (h 1 1 (by decide) (by decide)),
    abs_le.mp (h 2 1 (by decide) (by decide)),
    abs_le.mp (h 3 1 (by decide) (by decide)),
    abs_le.mp (h 4 1 (by decide) (by decide)),
    abs_le.mp (h 0 2 (by decide) (by decide)),
    abs_le.mp (h 1 2 (by decide) (by decide)),
    abs_le.mp (h 2 2 (by decide) (by decide)),
    abs_le.mp (h 3 2 (by decide) (by decide)),
    abs_le.mp (h 0 3 (by decide) (by decide)),
    abs_le.mp (h 1 3 (by decide) (by decide)),
    abs_le.mp (h 2 3 (by decide) (by decide)),
    abs_le.mp (h 3 3 (by decide) (by decide)),
    abs_le.mp (h 0 4 (by decide) (by decide)),
    abs_le.mp (h 1 4 (by decide) (by decide)),
    abs_le.mp (h 2 4 (by decide) (by decide)),
    abs_le.mp (h 0 5 (by decide) (by decide)),
    abs_le.mp (h 1 5 (by decide) (by decide)),
    abs_le.mp (h 2 5 (by decide) (by decide)),
    abs_le.mp (h 0 6 (by decide) (by decide)),
    abs_le.mp (h 1 6 (by decide) (by decide)),
    abs_le.mp (h 0 7 (by decide) (by decide)),
    abs_le.mp (h 0 8 (by decide) (by decide)),
    abs_le.mp (extra)]

theorem small_zero (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^9)
    (up : 0 < U^2) (h : Core u s U)
    (extra : Fits u s U 1 7) : small u s = 0 := by
  apply vanishes (small_dvd eq cap)
  unfold small
  have pos := up
  constructor <;> linarith only [
    pos,
    abs_le.mp (h 0 0 (by decide) (by decide)),
    abs_le.mp (h 1 0 (by decide) (by decide)),
    abs_le.mp (h 2 0 (by decide) (by decide)),
    abs_le.mp (h 3 0 (by decide) (by decide)),
    abs_le.mp (h 4 0 (by decide) (by decide)),
    abs_le.mp (h 0 1 (by decide) (by decide)),
    abs_le.mp (h 1 1 (by decide) (by decide)),
    abs_le.mp (h 2 1 (by decide) (by decide)),
    abs_le.mp (h 3 1 (by decide) (by decide)),
    abs_le.mp (h 4 1 (by decide) (by decide)),
    abs_le.mp (h 0 2 (by decide) (by decide)),
    abs_le.mp (h 1 2 (by decide) (by decide)),
    abs_le.mp (h 2 2 (by decide) (by decide)),
    abs_le.mp (h 3 2 (by decide) (by decide)),
    abs_le.mp (h 0 3 (by decide) (by decide)),
    abs_le.mp (h 1 3 (by decide) (by decide)),
    abs_le.mp (h 2 3 (by decide) (by decide)),
    abs_le.mp (h 3 3 (by decide) (by decide)),
    abs_le.mp (h 0 4 (by decide) (by decide)),
    abs_le.mp (h 1 4 (by decide) (by decide)),
    abs_le.mp (h 2 4 (by decide) (by decide)),
    abs_le.mp (h 0 5 (by decide) (by decide)),
    abs_le.mp (h 1 5 (by decide) (by decide)),
    abs_le.mp (h 2 5 (by decide) (by decide)),
    abs_le.mp (h 0 6 (by decide) (by decide)),
    abs_le.mp (h 1 6 (by decide) (by decide)),
    abs_le.mp (h 0 7 (by decide) (by decide)),
    abs_le.mp (h 0 8 (by decide) (by decide)),
    abs_le.mp (extra)]

end ErdosWoods.Three.Edge
