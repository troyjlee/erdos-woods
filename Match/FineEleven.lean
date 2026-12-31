import Match.FineGap

/-! # The center eleventh-power comparison at index thirty-two -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y : ℕ}

namespace FinePair
def eleven : Rates :=
  ⟨466,534,65763290871202,58702965282528,5388044642226,5465332577841,
    230919484407664,128078959218568,11,10,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem eleven_valid : eleven.Valid (Thousand.catalog .n32) := by decide +kernel

theorem high_eleven (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^11) (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    57288015175841*log ((y:ℝ)+1) ≤ 195694879602773*log ((x:ℝ)+1)+775593000000000 := by
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready eleven_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,eleven,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := capped_full_k (by omega) (by omega) (by decide : 10≤10) (same 1 (by decide)) cap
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

theorem match_center_eleven_fine (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^11) : x+1<2^85 := by
  by_contra! big
  have a := Nat.pow_lt_pow_left (Dividing.center_lower_11 lt same div cap) (by decide : 8≠0)
  have b : (x+1)^88 < 2^41 * (y+1)^24 := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at a
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^8))
    exact a.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  have lo := log_of_bounds b
  have ge := log_le_log (pow_pos (by norm_num : (0:ℝ)<2) 85) (show (2:ℝ)^85≤x+1 by exact_mod_cast big)
  rw [log_pow] at ge
  norm_num only [Nat.cast_ofNat] at lo ge
  have wide : 5^11*(x+2)≤y := by
    by_contra! small
    have up := near_low small
    linarith only [lo,up,ge,log_two_gt_d9]
  have high := FinePair.high_eleven (by omega) same cap (by omega) wide
  linarith only [high,lo,ge,log_two_gt_d9]

#print axioms match_center_eleven_fine
end ErdosWoods.Three
