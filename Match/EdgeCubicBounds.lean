import Match.EdgeCubic

/-!
# Size conditions for the order-three certificates

The common monomials have i ≤ 6 and 5i+3j ≤ 39, with the boundary
point (6,3) omitted. The small-multiplier pair adds (2,10) and (1,12).
The large-multiplier pair adds (7,0) and (7,1). The 2¹⁶⁷ coefficient
allowance includes 2¹³ for clearing the denominator in the jet identities.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4000

namespace ErdosWoods.Three.Edge.Eleven

def Fits (u s U : ℤ) (i j : ℕ) : Prop :=
  |2^167 * u^i * s^j| ≤ U^3

def Core (u s U : ℤ) : Prop :=
  ∀ i j : ℕ, i ≤ 6 → 5*i+3*j ≤ 39 → i ≠ 6 ∨ j < 3 → Fits u s U i j

variable {u s U : ℤ}

private theorem vanishes {P : ℤ} (dvd : U^3 ∣ 2^13 * P)
    (small : -(U^3) < 2^13 * P ∧ 2^13 * P < U^3) : P = 0 := by
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    have lt : |2^13 * P| < |U^3| :=
      (abs_lt.mpr small).trans_le (le_abs_self _)
    exact_mod_cast (show ((2^13 * P).natAbs:ℤ) < (U^3).natAbs by
      simpa only [Int.natCast_natAbs] using lt))
  exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem low_impossible (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^10)
    (size : 2^3000 ≤ u.natAbs) (up : 0 < U^3) (h : Core u s U)
    (extra0 : Fits u s U 2 10)
    (extra1 : Fits u s U 1 12) : False := by
  apply low_separate (s := s) size
  case' a => apply vanishes (lowA_dvd eq cap); unfold lowA
  case' b => apply vanishes (lowB_dvd eq cap); unfold lowB
  all_goals
    have pos := up
    constructor <;> linarith only [
      pos,
      abs_le.mp extra0,
      abs_le.mp extra1,
      abs_le.mp (h 0 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 10 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 11 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 12 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 13 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 10 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 11 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 2 (by decide) (by decide) (by decide))]

theorem high_impossible (eq : 2*U = 2+s*u*(u+1)) (cap : U ∣ (u-1)^10)
    (size : 2^3000 ≤ u.natAbs) (up : 0 < U^3) (h : Core u s U)
    (extra0 : Fits u s U 7 0)
    (extra1 : Fits u s U 7 1) : False := by
  apply high_separate (s := s) size
  case' a => apply vanishes (highA_dvd eq cap); unfold highA
  case' b => apply vanishes (highB_dvd eq cap); unfold highB
  all_goals
    have pos := up
    constructor <;> linarith only [
      pos,
      abs_le.mp extra0,
      abs_le.mp extra1,
      abs_le.mp (h 0 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 10 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 11 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 12 (by decide) (by decide) (by decide)),
      abs_le.mp (h 0 13 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 10 (by decide) (by decide) (by decide)),
      abs_le.mp (h 1 11 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 2 9 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 7 (by decide) (by decide) (by decide)),
      abs_le.mp (h 3 8 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 5 (by decide) (by decide) (by decide)),
      abs_le.mp (h 4 6 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 2 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 3 (by decide) (by decide) (by decide)),
      abs_le.mp (h 5 4 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 0 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 1 (by decide) (by decide) (by decide)),
      abs_le.mp (h 6 2 (by decide) (by decide) (by decide))]

end ErdosWoods.Three.Edge.Eleven
