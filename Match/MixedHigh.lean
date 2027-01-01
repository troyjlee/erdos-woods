import Match.MixedSelected
import Match.ConcentratedSupportCut
import Match.HighAverage

/-! # The tenfold-jump product forces simple neutral primes -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 800
noncomputable section
namespace ErdosWoods.Three
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
open ConcentratedSupport
variable {x y s : ℕ}

namespace Mixed

def fifthRates : Rates :=
  ⟨124,100,14698043168092,13215332197440,1179073925146,2364319666668,
   58390530103722,32553168291834,11,5,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem fifthValid : fifthRates.Valid (Thousand.catalog .n32) := by decide +kernel

theorem pressure (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hi : 1155≤highPart (x+1) (y+1)) :
    let P := log (highPart (x+1) (y+1))
    let S := log (singlePart (y+1))
    3250104286*log ((x:ℝ)+1) + 27248334205190*P <
      7789825932054*S + 277017000000000*log 2 ∧
    170998877994*log ((x:ℝ)+1) + 17431675440168*P <
      4519241170244*S + 231086000000000*log 2 := by
  have paid := Nat.le_of_dvd (by omega : 0<y+1)
    (highPart_ninth (by omega : 0<x+1) (by omega) (div 1 (by decide)))
  have h := (Nat.mul_le_mul_left (x+1) (Nat.pow_le_pow_left hi 9)).trans paid
  have hx : 0<x := lt_of_lt_of_le (by decide) (gap_floor lt same div gap).1
  have lo : 3*2^72≤y := by linarith only [hx,h]
  have wide : 5^11*(x+2)≤y := by linarith only [hx,h]
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  obtain ⟨a,b,c⟩ := selected_costs lt same div gap
  norm_num only [Nat.cast_succ] at a b c
  have p := gap_log lt same div gap
  have step := log_nonneg (by exact_mod_cast pos (x+1) (y+1) 1 2 :
    (1:ℝ)≤matchedLayer (x+1) (y+1) 1 2)
  obtain ⟨_,mul⟩ := FinePair.excess_multiplier lt same div gap
  constructor
  · have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
    have upper := Rates.estimate ready fifthValid (rowTransfer.height.rows.six _ y ready)
    norm_num [Rates.fee,Rates.marked,fifthRates,Thousand.catalog,Thousand.shape32] at upper
    rw [←central,←all,log_split hx] at upper
    rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
      linarith only [left,right,upper,a,b,mul,p,step,log_two_gt_d9,log_two_lt_d9,
        log_three_gt_d9,log_five_gt_d9]
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready ninthValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,ninthRates,Thousand.catalog,Thousand.shape50] at upper
  rw [←central,←all,log_split hx] at upper
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,a,c,mul,p,step,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

end Mixed

/-- Quantitative comparison between the entire tenfold factor and
the primes that stay at exponent one. No lower cutoff on the centre. -/
theorem match_simple_high (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let P := highPart (x+1) (y+1)
    let S := singlePart (y+1)
    P^7 < 1155^7*S^2 ∧ P^4 < 2^53*S := by
  let P := highPart (x+1) (y+1)
  let S := singlePart (y+1)
  have pp : 0<P := highPart_pos _ _
  have sp : 0<S := singlePart_pos _
  by_cases hi : 1155≤P
  · obtain ⟨s,_,gap,_⟩ := high_data lt same div
    obtain ⟨a,b⟩ := Mixed.pressure lt same div gap hi
    have ns := log_nonneg (by exact_mod_cast sp : (1:ℝ)≤S)
    have h := log_lt_log (by positivity : (0:ℝ)<(P:ℝ)^5)
      (show (P:ℝ)^5 < 2^59*((x:ℝ)+1) by exact_mod_cast (match_high_upper lt same div).2)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    have low := log_le_log (by positivity : (0:ℝ)<2^356)
      (show (2:ℝ)^356≤1155^35 by exact_mod_cast (by decide : (2:ℕ)^356≤1155^35))
    rw [log_pow,log_pow] at low
    norm_num only [Nat.cast_ofNat] at low
    change 3250104286*log ((x:ℝ)+1)+27248334205190*log P <
      7789825932054*log S+277017000000000*log 2 at a
    change 170998877994*log ((x:ℝ)+1)+17431675440168*log P <
      4519241170244*log S+231086000000000*log 2 at b
    have t : (P:ℝ)^7 < 1155^7*(S:ℝ)^2 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [a,h,ns,low,log_two_gt_d9]
    have u : (P:ℝ)^4 < 2^53*S := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [b,h,ns,log_two_gt_d9]
    exact ⟨by exact_mod_cast t,by exact_mod_cast u⟩
  have sm : P<1155 := by omega
  exact ⟨(Nat.pow_lt_pow_left sm (by decide : 7≠0)).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos sp)),
    ((Nat.pow_le_pow_left sm.le 4).trans_lt (by decide : (1155:ℕ)^4<2^53)).trans_le
      (Nat.le_mul_of_pos_right _ sp)⟩

#print axioms match_simple_high
end ErdosWoods.Three
