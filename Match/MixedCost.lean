import Match.MixedValuations

/-! # Spectral prices for mixed quotients

Keep two repeated layers at the centre. This distinguishes a prime of
type (1,2) from one with a larger jump. The two calibrations bound the
simple neutral part and the union of the simple and double parts.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Mixed
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
open ConcentratedSupport

variable {x y s : ℕ}

def simpleRates : Rates :=
  ⟨93,100,9085043617645,8303323272380,708079193093,1568799491656,
    41105324466687,23152104651345,11,2,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem simpleValid : simpleRates.Valid (Thousand.catalog .n50) := by decide +kernel

theorem simple_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) :
    542287756868*log ((x:ℝ)+1) + 6460647761487*log s <
      2468030691009*(2*log (singlePart (y+1)) + log (matchedLayer (x+1) (y+1) 1 2)) +
        234036000000000*log 2 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap big
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready simpleValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,simpleRates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  obtain ⟨a,b,_,_⟩ := counts lt same div gap
  norm_num only [Nat.cast_succ] at a b
  obtain ⟨_,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,a,b,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

def doubleRates : Rates :=
  ⟨92,100,12622307499836,11279458029120,1030915667714,2561493695634,
    45195432820482,25241355095852,11,2,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem doubleValid : doubleRates.Valid (Thousand.catalog .n32) := by decide +kernel

theorem double_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) :
    2553093297492*log ((x:ℝ)+1) + 7897798179532*log s <
      4613650574918*(2*log (singlePart (y+1)) + log (matchedLayer (x+1) (y+1) 2 2) +
        log (matchedLayer (x+1) (y+1) 1 2)) + 226502000000000*log 2 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap big
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready doubleValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,doubleRates,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  obtain ⟨_,_,a,b⟩ := counts lt same div gap
  norm_num only [Nat.cast_succ] at a b
  obtain ⟨_,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,a,b,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]


#print axioms simple_cost
#print axioms double_cost
end ErdosWoods.Three.Mixed
