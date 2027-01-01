import Match.MixedCost

/-! # Bounds for arbitrary mixtures of quotient primes
The estimates with the (1,2) layer retained apply even when that
layer is larger than the product of neutral primes. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 900
noncomputable section
namespace ErdosWoods.Three
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Real
open ConcentratedSupport

variable {x y s : ℕ}
namespace Mixed

theorem gap_log (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    2*log (highPart (x+1) (y+1)) + log (matchedLayer (x+1) (y+1) 1 2) ≤ log s := by
  have pp := highPart_pos (x+1) (y+1)
  have tp := pos (x+1) (y+1) 1 2
  have lo := (gap_floor lt same div gap).2
  have u := (Nat.le_of_dvd (by omega : 0<s-2) (gap_dvd lt same div gap)).trans (Nat.sub_le _ _)
  have h := log_le_log (by positivity : (0:ℝ) < (highPart (x+1) (y+1):ℝ)^2 *
    (matchedLayer (x+1) (y+1) 1 2:ℝ)) (show (highPart (x+1) (y+1):ℝ)^2 *
      (matchedLayer (x+1) (y+1) 1 2:ℝ) ≤ s by exact_mod_cast u)
  rwa [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h

theorem bounds (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let S := log (singlePart Y)
    let T := log (matchedLayer X Y 1 2)
    let D := log (matchedLayer X Y 2 2)
    log X < 311*log 2 + 5*(2*S+T) ∧
    log X < 343*log 2 + 10*S ∧
    log X < 58*log 2 + 2*(2*S+D+T) ∧
    log X < 70*log 2 + 2*(2*S+D) := by
  dsimp only
  have sp := log_nonneg (by exact_mod_cast singlePart_pos (y+1) :
    (1:ℝ)≤singlePart (y+1))
  have tp := log_nonneg (by exact_mod_cast pos (x+1) (y+1) 1 2 :
    (1:ℝ)≤matchedLayer (x+1) (y+1) 1 2)
  have dp := log_nonneg (by exact_mod_cast pos (x+1) (y+1) 2 2 :
    (1:ℝ)≤matchedLayer (x+1) (y+1) 2 2)
  by_cases big : 2^25≤x+1
  · obtain ⟨s,lo,gap,_⟩ := high_data lt same div
    have fl := log_floor lo
    have ep := gap_log lt same div gap
    have sel := (match_high_split lt same div).1
    have three := log_le_log (by norm_num : (0:ℝ)<3)
      (show (3:ℝ)≤highPart (x+1) (y+1) by exact_mod_cast sel)
    have a := simple_cost lt same div gap big
    have b := double_cost lt same div gap big
    rw [Nat.cast_succ]
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [fl,a,sp,tp,log_two_gt_d9]
    · linarith only [fl,a,ep,three,sp,log_two_lt_d9,log_three_gt_d9]
    · linarith only [fl,b,sp,tp,dp,log_two_gt_d9]
    · linarith only [fl,b,ep,three,sp,dp,log_two_lt_d9,log_three_gt_d9]
  have h := log_lt_log (by positivity : (0:ℝ)<(↑(x+1:ℕ):ℝ))
    (show (↑(x+1:ℕ):ℝ)<2^25 by exact_mod_cast lt_of_not_ge big)
  rw [log_pow,Nat.cast_ofNat] at h
  exact ⟨by linarith only [h,sp,tp,log_two_gt_d9],
    by linarith only [h,sp,log_two_gt_d9], by linarith only [h,sp,dp,tp,log_two_gt_d9],
    by linarith only [h,sp,dp,log_two_gt_d9]⟩

private theorem power {X A n k : ℕ} (xp : 0<X) (ap : 0<A)
    (h : log X < (n:ℝ)*log 2 + (k:ℝ)*log A) :
    X < 2^n*A^k := by
  have result : (X:ℝ) < 2^n*(A:ℝ)^k := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_mul (by positivity) (by positivity),log_pow,log_pow]
  exact_mod_cast result

end Mixed
open Mixed

/-- The (1,2) product is the only loss besides the simple part. -/
theorem match_simple_step (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^311*((singlePart (y+1))^2 * matchedLayer (x+1) (y+1) 1 2)^5 := by
  have a := singlePart_pos (y+1)
  have b := Mixed.pos (x+1) (y+1) 1 2
  apply Mixed.power (by omega) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  exact (Mixed.bounds lt same div).1

theorem match_simple_product (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^343*(singlePart (y+1))^10 := by
  apply Mixed.power (by omega) (singlePart_pos _)
  norm_num only [Nat.cast_ofNat]
  exact (Mixed.bounds lt same div).2.1

theorem match_double_step (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^58*((singlePart (y+1))^2 * matchedLayer (x+1) (y+1) 2 2 *
      matchedLayer (x+1) (y+1) 1 2)^2 := by
  have a := singlePart_pos (y+1)
  have b := Mixed.pos (x+1) (y+1) 1 2
  have c := Mixed.pos (x+1) (y+1) 2 2
  apply Mixed.power (by omega) (by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  exact (Mixed.bounds lt same div).2.2.1

theorem match_double_product (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^70*((singlePart (y+1))^2 * matchedLayer (x+1) (y+1) 2 2)^2 := by
  have a := singlePart_pos (y+1)
  have c := Mixed.pos (x+1) (y+1) 2 2
  apply Mixed.power (by omega) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  exact (Mixed.bounds lt same div).2.2.2

#print axioms match_simple_step
#print axioms match_simple_product
#print axioms match_double_step
#print axioms match_double_product
end ErdosWoods.Three
