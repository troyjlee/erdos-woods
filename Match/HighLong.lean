import Match.HighCost
import Match.CappedPair

/-!
# Excess at the index-fifty height comparison

The untruncated large-center valuation v is at most
10u + e, where u is the smaller-center valuation and e is the valuation
of the excess factor. This gives the local estimate
v + 9 ≤ 10u + min(v−1,9) + e.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y s E : ℕ}

namespace FinePair

open private log_budget from Match.HighCost

private theorem nine_excess {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors)
    (cap : Y∣E*X^10) (ep : 0<E) :
    log Y + 9*log (rad X) ≤ 10*log X+allRepeated 9 Y+log E := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      (Y.factorization p:ℝ)*log p + 9*log p ≤
        10*((X.factorization p:ℝ)*log p)+
        (min (Y.factorization p-1) 9:ℕ)*log p+
        (E.factorization p:ℝ)*log p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd hy.ne'
      (mul_ne_zero ep.ne' (pow_ne_zero _ hx.ne'))).mpr cap p
    rw [Nat.factorization_mul ep.ne' (pow_ne_zero _ hx.ne'),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    have hu := pr.factorization_pos_of_dvd hx.ne' dv
    have z : Y.factorization p+9 ≤
        10*X.factorization p + min (Y.factorization p-1) 9 + E.factorization p := by omega
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
    linarith only [w]
  have total := sum_le_sum term
  simp only [sum_add_distrib,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total.trans (add_le_add le_rfl (log_budget ep Y))

end FinePair

theorem high_long_height_tight (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E) :
    log ((y:ℝ)+1) ≤ 3.332993*log ((x:ℝ)+1) + 21.283 + 0.10166*log E := by
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  rcases lt_or_ge y (3*2^72) with small|big
  · have cut := log_centre_cut small
    norm_num only [Nat.cast_ofNat] at cut
    obtain ⟨bot,band⟩ := FinePair.excess_band lt same div cap ep
    rcases band with hi|hi|⟨_,hi⟩|hi <;>
      linarith only [hi,cut,bot,budget,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! bad
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big, big⟩
  have upper := Rates.estimate ready pair_ten_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,pair_ten,Thousand.catalog,Thousand.shape50] at upper
  rw [←central,←all,log_split hx] at upper
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have middle := log_rad_le (by omega : 0<x+1)
  rw [Nat.cast_succ] at middle
  have c := FinePair.nine_excess (by omega) (by omega) (same 1 (by decide)) cap ep
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at c
  linarith only [c,upper,outer,middle,log_centre_nonneg x,budget]

theorem high_long_height (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E) :
    log ((y:ℝ)+1) ≤ 3.332993*log ((x:ℝ)+1) + 21.283 + 0.102*log E := by
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  linarith only [high_long_height_tight lt same div cap ep,budget]

private theorem high_long_logs (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (arith : (x+1)^4≤9*E^2*s^7) :
    8*log ((x:ℝ)+1) < 1080*log 2+13*log E := by
  obtain ⟨pos,mul⟩ := FinePair.excess_multiplier lt same div gap
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have a := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^4)
    (show ((x:ℝ)+1)^4≤9*(E:ℝ)^2*(s:ℝ)^7 by exact_mod_cast arith)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    show (9:ℝ)=3^2 by norm_num,log_pow,log_pow,log_pow,log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have h := high_long_height_tight lt same div cap ep
  linarith only [a,mul,h,budget,log_two_gt_d9,log_three_lt_d9]

theorem high_long_eight (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (arith : (x+1)^4≤9*E^2*s^7) :
    (x+1)^8 < 2^1080*E^13 := by
  have goal : ((x:ℝ)+1)^8 < 2^1080*(E:ℝ)^13 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    exact high_long_logs lt same div cap ep gap arith
  exact_mod_cast goal

theorem high_long (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (arith : (x+1)^4≤9*E^2*s^7) :
    (x+1)^3 < 2^405*E^5 := by
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have goal : ((x:ℝ)+1)^3 < 2^405*(E:ℝ)^5 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [high_long_logs lt same div cap ep gap arith,budget]
  exact_mod_cast goal

#print axioms high_long_height_tight
#print axioms high_long_height
#print axioms high_long_eight
#print axioms high_long
end ErdosWoods.Three
