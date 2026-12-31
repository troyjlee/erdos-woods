import Match.FineLong

/-! # The center fourteenth-power comparison at index fifty -/

set_option autoImplicit false
set_option exponentiation.threshold 2000
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y : ℕ}

namespace FinePair
def fourteen : Rates :=
  ⟨500,500,47079706310500,43008517470500,3646457908181,3079263638000,
    219071334411991,123511164076991,11,13,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem fourteen_valid : fourteen.Extended (Thousand.catalog .n50) := by decide +kernel

theorem high_fourteen (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    41213351518000*log ((y:ℝ)+1) ≤ 140247193729500*log ((x:ℝ)+1)+820262200000000 := by
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.extended_estimate ready fourteen_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,fourteen,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := capped_full_k (by omega) (by omega) (by decide : 13≤13) (same 1 (by decide)) cap
  have r := log_rad_le (by positivity : 0<x+1)
  rw [Nat.cast_succ] at r
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [r,w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

end FinePair

private theorem log_of_bounds {i j k : ℕ}
    (h : (x+1)^i < 2^k * (y+1)^j) :
    (i:ℝ)*log ((x:ℝ)+1) < k*log 2 + j*log ((y:ℝ)+1) := by
  have a : ((x:ℝ)+1)^i < 2^k*((y:ℝ)+1)^j := by exact_mod_cast h
  have b := log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at b
  exact b

private theorem near_low (small : y<5^11*(x+2)) :
    log ((y:ℝ)+1)≤27*log 2+log ((x:ℝ)+1) := by
  have up := log_le_log (by positivity : (0:ℝ)<y+1)
    (show (y:ℝ)+1≤2^27*(x+1) by exact_mod_cast (show y+1≤2^27*(x+1) by omega))
  rwa [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at up

theorem match_center_fourteen_fine (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^14) : x+1<2^606 := by
  by_contra! big
  have b := Dividing.Fourteen.lower (by omega) lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide)) (by omega) cap
  have lo := log_of_bounds b
  have ge := log_le_log (pow_pos (by norm_num : (0:ℝ)<2) 606) (show (2:ℝ)^606≤x+1 by exact_mod_cast big)
  rw [log_pow] at ge
  norm_num only [Nat.cast_ofNat] at lo ge
  have wide : 5^11*(x+2)≤y := by
    by_contra! small
    have up := near_low small
    linarith only [lo,up,ge,log_two_gt_d9]
  have high := FinePair.high_fourteen (by omega) same cap (by omega) wide
  linarith only [high,lo,ge,log_two_gt_d9]

#print axioms match_center_fourteen_fine
end ErdosWoods.Three
