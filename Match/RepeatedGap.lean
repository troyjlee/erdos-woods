import Match.PrimeCofactor

/-! # A shared quotient cannot contain a large simple prime -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders
open Real Finset ConcentratedSupport RepeatedCofactor

variable {x y s V p e q m : ℕ}

private theorem one_copy {Y : ℕ}
    (repeated : ∀ p : ℕ, p.Prime → p∣Y → 2≤Y.factorization p) :
    log (rad Y) ≤ allRepeated 3 Y := by
  rw [log_rad_sum,allRepeated]
  apply sum_le_sum
  intro p mem
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp mem
  have z := repeated p hp d
  have le : 1≤min (Y.factorization p-1) 3 := by omega
  exact le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ)≤p))
    (by exact_mod_cast le)

theorem match_repeated_gap (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^40≤x+1)
    (repeated : ∀ r : ℕ, r.Prime → r∣y+1 → 2≤(y+1).factorization r) :
    s<3*(x+1) := by
  by_contra! h
  have step := log_le_log (by positivity : (0:ℝ)<3*((x:ℝ)+1))
    (show (3:ℝ)*((x:ℝ)+1)≤s by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity)] at step
  have mid := one_copy repeated
  have cost := log_rad_le (by omega : 0<x+1)
  norm_num only [Nat.cast_succ] at cost
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready localValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,localRates,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  rw [←central] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have high := log_le_log (by positivity : (0:ℝ)<2^40)
    (show (2:ℝ)^40≤(x:ℝ)+1 by exact_mod_cast big)
  rw [log_pow,Nat.cast_ofNat] at high
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9,step,high,cost]

#print axioms match_repeated_gap
end ErdosWoods.Three
