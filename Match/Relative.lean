import Match.Estimates

/-!
# Relative estimates under a three-position match

For a matching pair the central radical is common to both starts.
The lower bound at y retains its coefficient, so only the complementary
coefficient needs to be paid using the size of x+1.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Real

variable {x y : ℕ}

theorem same_radicals (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    rad (x+1) = rad (y+1) ∧ tripleRad x = tripleRad y := by
  have eq : x.primeFactors = y.primeFactors := same 0 (by decide)
  constructor
  · simp only [rad, same 1 (by decide)]
  unfold tripleRad rad
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    eq, same 1 (by decide), same 2 (by decide)]

theorem log_rad_le {n : ℕ} (h : 0 < n) : log (rad n) ≤ log n :=
  log_le_log (by exact_mod_cast pos_rad _) (by exact_mod_cast
    (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n) : rad n ≤ n))

theorem power_of_logs {i j k : ℕ}
    (le : (i:ℝ) * log ((y:ℝ)+1) < k * log 2 + j * log ((x:ℝ)+1)) :
    (y+1)^i < 2^k * (x+1)^j := by
  have h : ((y:ℝ)+1)^i < 2^k * ((x:ℝ)+1)^j := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    exact le
  exact_mod_cast h

end ErdosWoods.Three
