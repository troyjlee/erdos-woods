import Match.FineGap

/-!
# Center caps 48/5 and 67/7

The local charge for 19/2 is still available for 48/5. At exponents
one through three in the smaller center, the integer part of 48u/5
equals that of 19u/2. At larger exponents the linear comparison has
enough slack even before rounding.

The bounds for 67/7 follow by raising its divisibility to the fifth
power and using 5·67 ≤ 7·48.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y s h : ℕ}

namespace FinePair

private theorem local_fifth {u v : ℕ} (hu : 1≤u) (hv : 5*v≤48*u) :
    260459504611*v + 2278820833224 ≤
      (2278820833224+260459504611)*u + 268623843146*min (v-1) 8 := by
  by_cases big : 4≤u
  · omega
  exact halfFits u v hu (by omega)

private theorem middle_fifth {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (cap : Y^5∣X^48) :
    260459504611*log Y + 2278820833224*log (rad X) ≤
      (2278820833224+260459504611)*log X + 268623843146*allRepeated 8 Y := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      260459504611*((Y.factorization p:ℝ)*log p)+2278820833224*log p ≤
        (2278820833224+260459504611)*((X.factorization p:ℝ)*log p)+
        268623843146*((min (Y.factorization p-1) 8:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hy.ne')
      (pow_ne_zero _ hx.ne')).mpr cap p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
      Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at le
    have z := local_fifth (pr.factorization_pos_of_dvd hx.ne' dv) le
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
    linarith only [w]
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total

private theorem high_fifth (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : (y+1)^5∣(x+1)^48) (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    2267966638061*log ((y:ℝ)+1) ≤ 8012818135541*log ((x:ℝ)+1)+17568407000000 := by
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := middle_fifth (by omega) (by omega) (same 1 (by decide)) cap
  rw [Nat.cast_succ,Nat.cast_succ] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

private theorem fifth_early (lo : 1000≤x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^10)
    (small : y<3*2^72 ∨ y<5^11*(x+2)) :
    3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+48*log 2 := by
  have b := log_le_log (by positivity : (0:ℝ)<2^9) (show (2:ℝ)^9≤x+1 from
    by exact_mod_cast (show 2^9≤x+1 by omega))
  rw [log_pow,Nat.cast_ofNat] at b
  rcases lt_or_ge y (5^11*(x+2)) with close|wide
  · have h : y+1≤2^27*(x+1) := by omega
    have l := log_le_log (by positivity : (0:ℝ)<y+1)
      (show (y:ℝ)+1≤2^27*(x+1) by exact_mod_cast h)
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at l
    linarith only [l,b,log_two_gt_d9]
  rcases lt_or_ge y (3*2^41) with low|big
  · have h := log_centre_cut low
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,b,log_two_gt_d9,log_three_lt_d9]
  have h := log_centre_cut (small.resolve_right wide.not_gt)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9,log_three_lt_d9,FinePair.middle (by omega) same cap big wide]

private theorem fifth_band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ 73*log ((x:ℝ)+1)<37*log 2+19*log ((y:ℝ)+1) ∧
    log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 ∧
    (3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+48*log 2 ∨
     2267966638061*log ((y:ℝ)+1) ≤ 8012818135541*log ((x:ℝ)+1)+17568407000000) := by
  have ten : y+1∣(x+1)^10 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp
    rw [←pow_mul]
    exact cap.trans (pow_dvd_pow _ (by decide))
  obtain ⟨pos,low,mul,_⟩ := band lt same div (by decide : 0<1) unitalFits
    (show (y+1)^1∣(x+1)^(9*1+1) by simpa using ten) gap
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! g
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  refine ⟨pos,low,mul,?_⟩
  by_cases early : y<3*2^72 ∨ y<5^11*(x+2)
  · exact .inl (fifth_early (dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide)))
      same ten early)
  push Not at early
  exact .inr (high_fifth hx same cap early.1 early.2)

end FinePair

theorem gap_fifth (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^43 ∧ s^3<2^62*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.fifth_band lt same div cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] <;>
    rcases hi with hi|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_fifth_descent (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^48≤2^56*h^49) :
    x+1<2^28 ∧ s^3<2^54*(x+1) := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.fifth_band lt same div cap gap
  have d : (x+1)^48≤2^7*s^49 := by
    rw [←even,mul_pow,←mul_assoc,←pow_add]
    exact descent
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^48)
    (show ((x:ℝ)+1)^48≤2^7*(s:ℝ)^49 by exact_mod_cast d)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with hi|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem fifth_of_seventh (cap : (y+1)^7∣(x+1)^67) : (y+1)^5∣(x+1)^48 := by
  apply (Nat.pow_dvd_pow_iff (by decide : 7≠0)).mp
  rw [Nat.pow_right_comm,←pow_mul (x+1)]
  exact (pow_dvd_pow_of_dvd cap 5).trans (by rw [←pow_mul];exact pow_dvd_pow _ (by decide))

theorem gap_seventh (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^7∣(x+1)^67)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^43 ∧ s^3<2^62*(x+1) :=
  gap_fifth lt same div (fifth_of_seventh cap) gap

theorem gap_seventh_descent (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^7∣(x+1)^67)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^48≤2^56*h^49) :
    x+1<2^28 ∧ s^3<2^54*(x+1) :=
  gap_fifth_descent lt same div (fifth_of_seventh cap) gap even descent

#print axioms gap_seventh
#print axioms gap_seventh_descent
end ErdosWoods.Three
