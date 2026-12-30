import Match.Costs

/-! # Three-term logarithmic inequalities from the six-row estimates -/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Real

variable {y : ℕ}

theorem nonneg_rad (n : ℕ) : 0 ≤ log (rad n) :=
  log_nonneg (by exact_mod_cast pos_rad n : (1:ℝ) ≤ rad n)

theorem log_centre_nonneg (y : ℕ) : 0 ≤ log ((y:ℝ)+1) :=
  log_nonneg (by simp)

theorem log_centre_cut {k : ℕ} (lt : y < 3*2^k) :
    log ((y:ℝ)+1) ≤ log 3 + (k:ℝ)*log 2 := by
  have le : (y:ℝ)+1 ≤ 3*2^k := by exact_mod_cast (Nat.succ_le_of_lt lt)
  apply (log_le_log (by positivity) le).trans
  rw [log_mul (by positivity) (by positivity), log_pow]

/-- Two positive-row units and one negative-row unit cover the intermediate range. -/
def short : Rates :=
  ⟨2, 1, 465416600754, 417064952401, 62474310019, 97743741005, 948022559494, 396609962603, 5, 2, false⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem short_valid : short.Valid (Thousand.catalog .n8) := by decide +kernel

theorem short_bound (analytic : SixInput Thousand.catalog) (hy : 3*2^41 ≤ y) :
    0.698635 * log ((y:ℝ)+1) + 0.103888 * log (rad (y+1)) +
      0.134233 * repeated 5 (y*(y+2)) + 0.210013 * repeated 2 (y+1) ≤
      log (tripleRad y) + 6.442 := by
  have ready : Row.Ready y (Thousand.catalog .n8).cut := ⟨hy, le_trans (by decide) hy⟩
  have e := Rates.estimate ready short_valid (analytic _ y ready)
  norm_num [Rates.fee,Rates.marked,short,Thousand.catalog,Thousand.shape8] at e
  linarith only [e, log_centre_nonneg y, nonneg_rad (y+1),
    repeated_nonneg 5 (y*(y+2)), repeated_nonneg 2 (y+1)]

end ErdosWoods.Three
