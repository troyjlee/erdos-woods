import Match.Center
import Match.CappedHeight
import Match.CappedPowers
import Match.CappedLoss
import Three.BeneluxFourteenHeight
import Three.BeneluxFifteenHeight

/-!
# Pairing the capped logarithmic estimates with arithmetic lower bounds

For the tenth and eleventh powers use the equal-weight estimates. For the
fourteenth and fifteenth powers the positive square row alone gives a smaller cutoff.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison.Orders Real

variable {x y : ℕ}

private theorem logs_of_power {i j k : ℕ}
    (h : (x+1)^i < 2^k * (y+1)^j) :
    (i:ℝ)*log ((x:ℝ)+1) < k*log 2 + j*log ((y:ℝ)+1) := by
  have a : ((x:ℝ)+1)^i < 2^k*((y:ℝ)+1)^j := by exact_mod_cast h
  have b := log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at b
  exact b

private theorem center_bound {k : ℕ}
    (h : log ((x:ℝ)+1) < k*log 2) : x+1 < 2^k := by
  have a : (x:ℝ)+1 < 2^k := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  exact_mod_cast a

theorem match_center_ten_small (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10) : x+1<2^65 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have start := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have low := logs_of_power (Dividing.Tenth.center_lower hx lt same l m r gap cap).2
  have high := match_height_ten same cap
  apply center_bound
  norm_num only [Nat.cast_ofNat] at low high ⊢
  linarith only [low,high,log_two_gt_d9]

theorem match_center_eleven_small (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^11) : x+1<2^105 := by
  have lt' := Nat.pow_lt_pow_left (Dividing.center_lower_11 lt same div cap) (by decide : 8≠0)
  have a : (x+1)^88 < 2^41 * (y+1)^24 := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at lt'
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^8))
    exact lt'.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide))
  have low := logs_of_power a
  have high := match_height_eleven same cap
  apply center_bound
  norm_num only [Nat.cast_ofNat] at low high ⊢
  linarith only [low,high,log_two_gt_d9]

theorem match_center_fourteen (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^14) : x+1<2^627 := by
  rcases lt_or_ge (x+1) (2^64) with small|big
  · exact small.trans (by decide +kernel)
  have low := logs_of_power (Dividing.Fourteen.lower (by omega) lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide)) big cap)
  have high := SquareRate.full same (by decide : 9≤13) cap
  apply center_bound
  norm_num only [Nat.cast_ofNat] at low high ⊢
  linarith only [low,high,log_two_gt_d9]

theorem match_center_fifteen (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^15) : x+1<2^4421 := by
  rcases lt_or_ge (x+1) (2^210) with small|big
  · exact small.trans (by decide +kernel)
  have low := logs_of_power (Dividing.Fifteen.lower (by omega) lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide)) big cap)
  have high := SquareRate.full same (by decide : 9≤14) cap
  apply center_bound
  norm_num only [Nat.cast_ofNat] at low high ⊢
  linarith only [low,high,log_two_gt_d9]

#print axioms match_center_ten_small
#print axioms match_center_eleven_small
#print axioms match_center_fourteen
#print axioms match_center_fifteen
end ErdosWoods.Three
