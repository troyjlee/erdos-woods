import Match.MixedEnds
import Match.MixedHigh

/-! # A uniform simple-prime cutoff with coupled endpoint costs -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 800
noncomputable section
namespace ErdosWoods.Three
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
open ConcentratedSupport

variable {x y s : ℕ}

namespace Mixed

theorem simple_price (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) :
    542287756868*log ((x:ℝ)+1) + 3992617070478*log s <
      4936061382018*log (singlePart (y+1)) + 217820000000000*log 2 := by
  obtain ⟨lo,_⟩ := large_of_centre lt same div gap big
  have wide : 7^11*(x+2)≤y := by
    have lp := (gap_floor lt same div gap).2
    have u := (Nat.mul_le_mul_left (x*(x+1)*(x+2)) (show 2≤s by omega)).trans gap.ge
    have a := Nat.mul_le_mul_right (x+2) (show 2^24*2^25 ≤ x*(x+1)
      from Nat.mul_le_mul (by omega) big)
    have b := Nat.mul_le_mul_left (2^24*2^25) (show 2^25 ≤ x+2 by omega)
    omega
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready simpleValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,simpleRates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  obtain ⟨a,b,_,_⟩ := counts lt same div gap
  norm_num only [Nat.cast_succ] at a b
  obtain ⟨_,mul⟩ := FinePair.excess_multiplier lt same div gap
  obtain ⟨pp,pe,_⟩ := match_high_split lt same div
  obtain ⟨odd,even⟩ := endpoint_gain hx lt same wide pp pe
    ((highPart_dvd (x+1) (y+1)).trans (div 1 (by decide)))
  by_cases par : 2∣y
  · have eq : x.primeFactors=y.primeFactors := same 0 (by decide)
    have ex := Nat.dvd_of_mem_primeFactors
      (eq.symm.subset (Nat.prime_two.mem_primeFactors par (by omega)))
    have dx : 8∣x*(x+2) := by
      rcases (show 4∣x ∨ 4∣x+2 by omega) with h|h
      · exact Nat.mul_dvd_mul h (by omega : 2∣x+2)
      exact Nat.mul_dvd_mul (by omega : 2∣x) h
    have rad := (log_rad_eight (by positivity) dx).trans (upper_end hx)
    have cost := gap_log lt same div gap
    linarith only [rad,upper,a,b,mul,even par,cost,log_two_gt_d9]
  have rad := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have tp := pos (x+1) (y+1) 1 2
  have sl := (gap_floor lt same div gap).2
  have st := (Nat.le_of_dvd (by omega : 0<s-2)
    (even_gap_dvd lt same div gap par)).trans (Nat.sub_le _ _)
  have h := log_le_log (by positivity : (0:ℝ) < 2*(highPart (x+1) (y+1):ℝ)^2 *
    (matchedLayer (x+1) (y+1) 1 2:ℝ)) (show 2*(highPart (x+1) (y+1):ℝ)^2 *
      (matchedLayer (x+1) (y+1) 1 2:ℝ) ≤ s by exact_mod_cast st)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat] at h
  linarith only [rad,upper,a,b,mul,odd par,h,log_two_gt_d9]

end Mixed

theorem log_simple_327 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    log (x+1:ℕ) < 327*log 2 + 9.103*log (singlePart (y+1)) := by
  have sp := log_nonneg (by exact_mod_cast singlePart_pos (y+1) :
    (1:ℝ)≤singlePart (y+1))
  by_cases big : 2^25≤x+1
  · obtain ⟨s,lo,gap,_⟩ := high_data lt same div
    have h := Mixed.simple_price lt same div gap big
    rw [Nat.cast_succ]
    linarith only [h,sp,log_floor lo,log_two_gt_d9]
  have h := log_lt_log (by positivity : (0:ℝ)<(↑(x+1:ℕ):ℝ))
    (show (↑(x+1:ℕ):ℝ)<2^25 by exact_mod_cast lt_of_not_ge big)
  rw [log_pow,Nat.cast_ofNat] at h
  linarith only [h,sp,log_two_gt_d9]

theorem match_simple_product_327 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^327*(singlePart (y+1))^10 := by
  have a := singlePart_pos (y+1)
  have sp := log_nonneg (by exact_mod_cast a : (1:ℝ)≤singlePart (y+1))
  have cut : (↑(x+1:ℕ):ℝ) < 2^327*(singlePart (y+1):ℝ)^10 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [sp,log_simple_327 lt same div]
  exact_mod_cast cut

theorem match_simple_neutral_327 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^327≤x+1) :
    ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  apply singlePart_witness (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide))
  intro eq
  have := match_simple_product_327 lt same div
  rw [eq,one_pow,mul_one] at this
  exact large.not_gt this

#print axioms match_simple_high
#print axioms match_simple_neutral_327
end ErdosWoods.Three
