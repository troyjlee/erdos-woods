import Match.Gap
import FourBound

/-!
# A sharper constant for matching triples

A matching pair pays for either repeated large prime factors or a
large power of two in the smaller window. The two parity cases and
the finite range are combined by `gap_upper`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Orders Real

variable {x y : ℕ}

theorem match_zero (same : ∀ i < 3, (0+i).primeFactors = (y+i).primeFactors) : y = 0 := by
  have h : (y+1).primeFactors = ∅ := (same 1 (by decide)).symm.trans (by simp)
  have := Nat.primeFactors_eq_empty.mp h
  omega

theorem match_height (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    log ((y:ℝ)+1) ≤ 3.596992 * log ((x:ℝ)+1)+20.345 := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · rw [match_zero same]; norm_num
  exact gap_upper rowTransfer.height.rows.six hx same

theorem match_power (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    (y+1)^5 < 2^147 * (x+1)^18 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height same, log_two_gt_d9, log_centre_nonneg x]

theorem match_power_tight (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    (y+1)^67 < 2^1967 * (x+1)^241 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height same, log_two_gt_d9, log_centre_nonneg x]

#print axioms match_height
#print axioms match_power
#print axioms match_power_tight

end ErdosWoods.Three
