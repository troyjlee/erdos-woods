import Match.CappedPair
import Match.CappedRow

/-!
# Improved exponents at three center power caps

The two equal-weight bounds apply at ten and eleven. At fourteen the
positive row alone gives exponent 17/5, or 95/28 after closer rounding.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Real
variable {x y : ℕ}

theorem match_power_ten (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^10) : (y+1)^3 < 2^93 * (x+1)^10 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height_ten same cap,log_two_gt_d9,log_centre_nonneg x]

theorem match_power_eleven (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^11) : (y+1)^31 < 2^962 * (x+1)^104 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height_eleven same cap,log_two_gt_d9,log_centre_nonneg x]

theorem match_height_fourteen_square (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) :
    log ((y:ℝ)+1) ≤ 3.391372 * log ((x:ℝ)+1) + 28.013 := by
  have h := match_square_capped same (by decide : 5≤13) cap
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_centre_nonneg x]

theorem match_power_fourteen_square (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) : (y+1)^5 < 2^203 * (x+1)^17 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height_fourteen_square same cap,log_two_gt_d9,log_centre_nonneg x]

theorem match_power_fourteen_tight (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) : (y+1)^28 < 2^1132 * (x+1)^95 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height_fourteen_square same cap,log_two_gt_d9,log_centre_nonneg x]

#print axioms match_power_ten
#print axioms match_power_eleven
#print axioms match_power_fourteen_square
#print axioms match_power_fourteen_tight
end ErdosWoods.Three
