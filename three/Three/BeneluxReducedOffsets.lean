import Three.BeneluxReducedOrientation

/-!
# Two simultaneous tests for each exterior prime product

Use adjacent exponents n+1 and n with arbitrary n. For the first
position write a^(n+1)/b^n = U/V in lowest terms and for the second
write (a+1)^(n+1)/(b+1)^n = W/Z. The upper product divides both
U+2V and W+Z, and the lower divides both U-V and W-2Z.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def num (x y n : ℕ) := low (x^(n+1)) (y^n)
def den (x y n : ℕ) := high (x^(n+1)) (y^n)

private theorem red {x y L : ℕ} (co : L.Coprime y)
    (step : x ≡ y [MOD L]) (n : ℕ) : num x y n ≡ y * den x y n [MOD L] := by
  apply Nat.ModEq.cancel_left_of_coprime
    ((co.pow_right n).of_dvd_right (Nat.gcd_dvd_right (x^(n+1)) (y^n)))
  unfold num den
  rw [low_mul,mul_left_comm,high_mul,←pow_succ']
  exact step.pow _

theorem upper_double {a b : ℕ} (lt : a < b) (m n : ℕ) :
    upper a b ∣ (num a b m + 2*den a b m).gcd
      (num (a+1) (b+1) n + den (a+1) (b+1) n) := by
  apply Nat.dvd_gcd _ ((upper_signs lt).opposite (by omega : (n+1)%2 ≠ n%2))
  have cop : (upper a b).Coprime b :=
    (Nat.Coprime.of_dvd (dvd_mul_right _ _) (Nat.gcd_dvd_left _ _) (cop_fresh a b)).symm
  have d : upper a b ∣ b-a := ((Nat.gcd_dvd_left _ _).trans
    (dvd_mul_left _ _)).trans (gap_dvd a b)
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((red cop ((Nat.modEq_iff_dvd' lt.le).mpr d) m).add_right (2*den a b m)).trans
  rw [←add_mul]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

theorem lower_double {a b : ℕ} (ha : 0 < a) (lt : a < b) (m n : ℕ) :
    lower a b ∣ (spread (num a b m) (den a b m)).gcd
      (spread (num (a+1) (b+1) n) (2*den (a+1) (b+1) n)) := by
  have h := lower_signs ha lt
  apply Nat.dvd_gcd (spread_dvd (h.positive (m+1) m))
  have cop : (lower a b).Coprime (b+1) :=
    (Nat.Coprime.of_dvd (dvd_mul_left _ _) (Nat.gcd_dvd_left _ _) (cop_fresh a b)).symm
  apply spread_dvd
  exact (red cop ((h.x₁.trans h.y₁.symm).add_right 1) n).trans
    ((h.y₁.add_right 1).mul_right _)

/-- The second difference cannot vanish when the first column has
a nontrivial common divisor: W=2Z would imply Z=1 and g divides 1. -/
theorem shifted_ne {a b : ℕ} (lt : a < b) (large : 1 < a.gcd b) (n : ℕ) :
    num (a+1) (b+1) n ≠ 2 * den (a+1) (b+1) n := by
  intro eq
  have t := (upper_signs lt).positive (n+1) n
  change num (a+1) (b+1) n ≡ den (a+1) (b+1) n [MOD a.gcd b] at t
  rw [eq, two_mul] at t
  have d : a.gcd b ∣ den (a+1) (b+1) n :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
      (by rw [add_zero]; exact t))
  have c : (num (a+1) (b+1) n).Coprime (den (a+1) (b+1) n) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by positivity))
  have h : a.gcd b ∣ (num (a+1) (b+1) n).gcd (den (a+1) (b+1) n) :=
    Nat.dvd_gcd (by rw [eq]; exact dvd_mul_of_dvd_right d _) d
  rw [c.gcd_eq_one] at h
  exact large.not_ge (Nat.le_of_dvd Nat.one_pos h)

#print axioms upper_double
#print axioms lower_double
#print axioms shifted_ne
end ErdosWoods.Three.Benelux.Reduced
