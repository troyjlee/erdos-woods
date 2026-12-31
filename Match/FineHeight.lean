import Match.FineRepeats

/-! # Combining the paired rows at indices eight and sixteen -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.FinePair
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y q r : ℕ}

theorem major (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (fit : Fits q 2278820833224 268623843146 r)
    (cap : (y+1)^q∣(x+1)^(9*q+1)) (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    (2007507133450+(r:ℝ))*log ((y:ℝ)+1) ≤
      (7752358630930+(r:ℝ))*log ((x:ℝ)+1) + 17568407000000 := by
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := center (by omega) (by omega) (same 1 (by decide)) fit cap
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

theorem middle (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^10) (big : 3*2^41≤y) (wide : 5^11*(x+2)≤y) :
    243655097303*log ((y:ℝ)+1) ≤ 925482708448*log ((x:ℝ)+1) + 1336705000000 := by
  have ready : Row.Ready y (Thousand.catalog .n8).cut := ⟨big,le_trans (by decide) big⟩
  have upper := Rates.estimate ready shortValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,shortRates,Thousand.catalog,Thousand.shape8] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := center (by omega) (by omega) (same 1 (by decide)) shortFits
    (show (y+1)^1∣(x+1)^(9*1+1) from by simpa using cap)
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

end ErdosWoods.Three.FinePair
