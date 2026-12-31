import Match.ConcentratedSupport

/-!
# A quantitative lower bound on simple neutral primes

Keep the first extra power at the centre, and all eleven available
extra powers at the ends. Combine the radical estimate with the fact
that any prime upgraded from exponent one divides s−2. The remaining
centre contribution must come from primes that occur exactly once
on each side of the match.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real

variable {x y s : ℕ}

namespace ConcentratedSupport

def rates : Rates :=
  ⟨8,9,800163621524,731527568509,62605901126,138037649048,
    3556292245734,2002376408262,11,1,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem valid : rates.Valid (Thousand.catalog .n50) := by decide +kernel

theorem large_bound {G : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 3*2^72 ≤ y) (wide : 5^11*(x+2)≤y)
    (gp : 0<G)
    (cost : 2*log (rad (x+1)) ≤ log ((x:ℝ)+1)+log (singlePart (y+1))+log G) :
    0.10986*log ((x:ℝ)+1) + 1.49104*log s <
      log (singlePart (y+1)) + 0.68252*log G + 47.193*log 2 := by
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    have l : x∣y := div 0 (by decide)
    rw [e,zero_dvd_iff] at l
    omega)
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have single := log_split_single (y+1)
  rw [←central] at single
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have ns := log_nonneg (show (1:ℝ) ≤ s by exact_mod_cast sp)
  have ng := log_nonneg (show (1:ℝ) ≤ G by exact_mod_cast gp)
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,single,cost,mul,ng,ns,log_centre_nonneg x,
      log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9]

theorem gap_floor (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    1000≤x ∧ 1155≤s := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at l
    omega)
  have st := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨t,lo,eq⟩ := dividing_gap_1155 (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0<x*(x+1)*(x+2)) (gap.symm.trans eq)
  exact ⟨st,e.symm ▸ lo⟩

theorem large_of_centre (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hi : 2^25 ≤ x+1) : 3*2^72 ≤ y ∧ 5^11*(x+2)≤y := by
  have lo := (gap_floor lt same div gap).2
  have p : x*(x+1)*(x+2)*2 ≤ 2*(y-x) := by
    rw [gap]
    exact Nat.mul_le_mul_left _ (by omega)
  have a := Nat.mul_le_mul_right (x+2) (show 2^24*2^25 ≤ x*(x+1)
    from Nat.mul_le_mul (by omega) hi)
  have b := Nat.mul_le_mul_left (2^24*2^25) (show 2^25 ≤ x+2 by omega)
  omega

theorem log_floor (lo : 1155≤s) : 61*log 2 ≤ 6*log s := by
  have e := log_le_log (by positivity : (0:ℝ)<2^61)
    (show (2:ℝ)^61≤(s:ℝ)^6 by exact_mod_cast
      ((by decide : (2:ℕ)^61≤1155^6).trans (Nat.pow_le_pow_left lo 6)))
  rw [log_pow,log_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  exact e

end ConcentratedSupport
open ConcentratedSupport

theorem log_singlePart_lower (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0.10986*log ((x:ℝ)+1)+0.8085*log s < log (singlePart (y+1)) + 47.193*log 2 := by
  obtain ⟨st,lo⟩ := gap_floor lt same div gap
  have ns := log_nonneg (show (1:ℝ) ≤ s by exact_mod_cast (show 1≤s by omega))
  have sp := log_nonneg (show (1:ℝ) ≤ singlePart (y+1) by exact_mod_cast singlePart_pos _)
  by_cases hi : 3*2^72 ≤ y ∧ 5^11*(x+2)≤y
  · have h := large_bound lt same div gap hi.1 hi.2 (by omega : 0<s)
      (log_gap_simple lt (by omega) same (div 1 (by decide)) gap)
    linarith only [h,ns]
  have mul := (FinePair.excess_multiplier lt same div gap).2
  rcases lt_or_ge y (3*2^72) with small | big
  · have bot := log_le_log (by positivity : (0:ℝ)<2^9)
      (show (2:ℝ)^9≤(x:ℝ)+1 by exact_mod_cast (show 2^9≤x+1 by omega))
    rw [log_pow] at bot
    have cut := log_centre_cut small
    norm_num only [Nat.cast_ofNat] at bot cut
    linarith only [cut,mul,bot,sp,log_two_gt_d9,log_three_lt_d9]
  have low : y+1 ≤ 2^27*(x+1) := by omega
  have u := log_le_log (by positivity : (0:ℝ)<(y:ℝ)+1)
    (show (y:ℝ)+1 ≤ 2^27*((x:ℝ)+1) by exact_mod_cast low)
  rw [log_mul (by positivity) (by positivity),log_pow] at u
  norm_num only [Nat.cast_ofNat] at u
  linarith only [u,mul,sp,log_centre_nonneg x,log_two_gt_d9]

theorem singlePart_lower (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    x+1 < 2^355*(singlePart (y+1))^10 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at l
    omega)
  have st := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  have pos := singlePart_pos (y+1)
  have h := log_singlePart_lower lt same div gap
  have sp := log_nonneg (show (1:ℝ) ≤ singlePart (y+1) by exact_mod_cast pos)
  have result : (x:ℝ)+1 < 2^355*(singlePart (y+1):ℝ)^10 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_floor lo,h,sp,log_two_gt_d9]
  exact_mod_cast result

#print axioms log_singlePart_lower
#print axioms singlePart_lower
end ErdosWoods.Three
