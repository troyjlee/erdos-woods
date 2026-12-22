import FourBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reading the large-height exponent without weakening it to 1001/1000

The last row has zero weights on the two clipped valuations. Its local
costs are therefore valid as soon as the n50 height cutoff is reached.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

namespace ErdosWoods.Comparison.Four
open Spectral Thousand Real Finset

private theorem lastFits :
    (band33.witness catalog).Fits (3*2^72) band33.band := by
  decide +kernel

private theorem last_estimate {y : ℕ} (hy : 3*2^72 ≤ y) :
    band33.band.price.Estimate band33.band.depth y := by
  have f := lastFits
  have h := f.weighted hy
    (Orders.spectralHeight.rows.six band33.size y (f.ready hy))
  obtain ⟨_,_,_,_,_,_,_,_,_,accepted⟩ := f
  exact h.estimate accepted (by omega)

theorem uniform_log {y : ℕ} (hy : 0 < y) :
    1.03973425 * log y - 27.397653 < log (blockRad y) := by
  have hn := log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ y)
  by_cases h : 3*2^72 ≤ y
  · have he := (last_estimate h).global hy
    norm_num [Profile.weight, Profile.peak, band33] at he
    linarith only [hn,he]
  · have hh := log_le_log (by exact_mod_cast hy : (0:ℝ) < y)
      (by exact_mod_cast (show y ≤ 2^74 by omega) : (y:ℝ) ≤ 2^74)
    rw [log_pow] at hh
    have hr : PassesAt 1000 y := ⟨hy,four_radical hy⟩
    have hg := log_le_log (by exact_mod_cast hy : (0:ℝ) < y)
      (by exact_mod_cast hr.lt_rad.le : (y:ℝ) ≤ blockRad y)
    norm_num at hh
    linarith only [hh,hg,log_two_lt_d9]

/-- An integer bound with a constant factor, uniform in the start. -/
theorem uniform_power {y : ℕ} (hy : 0 < y) :
    y^27 < 2^1028 * blockRad y^26 := by
  by_contra! bad
  have hr : 0 < blockRad y := pos_rad _
  have logs := log_le_log (by positivity : (0:ℝ) < 2^1028 * (blockRad y:ℝ)^26)
    (by exact_mod_cast bad : (2:ℝ)^1028 * (blockRad y:ℝ)^26 ≤ (y:ℝ)^27)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at logs
  push_cast at logs
  have hn := log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ y)
  linarith only [uniform_log hy, hn, logs, log_two_gt_d9]

private theorem passes_of_log {y k : ℕ} (hy : 0 < y)
    (h : ((k:ℝ)+1) * log y < k * log (blockRad y)) : PassesAt k y := by
  refine ⟨hy, ?_⟩
  by_contra! bad
  have hr : 0 < blockRad y := pos_rad _
  have logs := log_le_log (by positivity : (0:ℝ) < (blockRad y:ℝ)^k)
    (by exact_mod_cast bad : (blockRad y:ℝ)^k ≤ (y:ℝ)^(k+1))
  rw [log_pow, log_pow] at logs
  push_cast at logs
  exact h.not_ge logs

theorem one_percent {y : ℕ} (hy : 0 < y) (hl : 922 ≤ log y) :
    y^101 < blockRad y^100 := by
  suffices PassesAt 100 y from this.2
  apply passes_of_log hy
  push_cast
  linarith only [uniform_log hy, hl]

theorem large_power {y : ℕ} (hy : 0 < y) (hl : 21527 ≤ log y) :
    y^27 < blockRad y^26 := by
  suffices PassesAt 26 y from this.2
  apply passes_of_log hy
  push_cast
  linarith only [uniform_log hy, hl]

#print axioms uniform_log
#print axioms uniform_power
#print axioms one_percent
#print axioms large_power

end ErdosWoods.Comparison.Four
