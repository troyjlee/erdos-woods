import Match.FineSeventh

/-!
# Height and gap bounds up to and including ratio 29/3

The center coefficient is rounded down at the critical valuation pair
(3,29). We keep the threshold on the short-height comparison to obtain
a separate bound on the gap multiplier in this range.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y s h : ℕ}

namespace FinePair

open private fifth_early from Match.FineSeventh

private theorem local_boundary {u v : ℕ} (hu : 1≤u) (hv : 3*v≤29*u) :
    257947400446*v + 2278820833224 ≤
      (2278820833224+257947400446)*u + 268623843146*min (v-1) 8 := by
  by_cases large : 3≤u
  · omega
  have w : 2*v≤19*u := by omega
  omega

theorem middle_boundary {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors)
    (cap : Y^3∣X^29) :
    257947400446*log Y + 2278820833224*log (rad X) ≤
      (2278820833224+257947400446)*log X + 268623843146*allRepeated 8 Y := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      257947400446*((Y.factorization p:ℝ)*log p)+2278820833224*log p ≤
        (2278820833224+257947400446)*((X.factorization p:ℝ)*log p)+
        268623843146*((min (Y.factorization p-1) 8:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hy.ne')
      (pow_ne_zero _ hx.ne')).mpr cap p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
      Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at le
    have z := local_boundary (pr.factorization_pos_of_dvd hx.ne' dv) le
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
    linarith only [w]
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total

theorem high_boundary (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : (y+1)^3∣(x+1)^29)
    (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    2265454533896*log ((y:ℝ)+1) ≤ 8010306031376*log ((x:ℝ)+1)+17568407000000 := by
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := middle_boundary (by omega) (by omega) (same 1 (by decide)) cap
  rw [Nat.cast_succ,Nat.cast_succ] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

theorem boundary_band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ 73*log ((x:ℝ)+1)<37*log 2+19*log ((y:ℝ)+1) ∧
    log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 ∧
    ((3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+48*log 2 ∧ log s < 23*log 2) ∨
     2265454533896*log ((y:ℝ)+1) ≤ 8010306031376*log ((x:ℝ)+1)+17568407000000) := by
  have ten : y+1∣(x+1)^10 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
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
  · have lo := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
    have a := fifth_early lo same ten early
    refine .inl ⟨a,?_⟩
    rcases early with cut|close
    · have u := log_centre_cut cut
      norm_num only [Nat.cast_ofNat] at u
      linarith only [a,u,mul,log_three_lt_d9,log_two_gt_d9]
    have b := log_le_log (by positivity : (0:ℝ)<2^9) (show (2:ℝ)^9≤x+1 from
      by exact_mod_cast (show 2^9≤x+1 by omega))
    rw [log_pow,Nat.cast_ofNat] at b
    have h : y+1≤2^27*(x+1) := by omega
    have u := log_le_log (by positivity : (0:ℝ)<y+1)
      (show (y:ℝ)+1≤2^27*(x+1) by exact_mod_cast h)
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at u
    linarith only [b,u,mul,log_two_gt_d9]
  push Not at early
  exact .inr (high_boundary hx same cap early.1 early.2)

private theorem boundary_bits {j k : ℕ} (pos : 0<s) (h : log ((x:ℝ)+1) < j*log 2)
    (u : log s < k*log 2) : x+1<2^j ∧ s<2^k := by
  have a : (x:ℝ)+1 < 2^j := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  have b : (s:ℝ)<2^k := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

end FinePair

theorem gap_boundary (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^43 ∧ s^3<2^63*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.boundary_band lt same div cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] <;>
    rcases hi with ⟨hi,_⟩|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_boundary_first (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^48≤2^80*s^49) :
    x+1<2^32 ∧ s<2^29 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.boundary_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^48)
    (show ((x:ℝ)+1)^48≤2^80*(s:ℝ)^49 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_boundary_second (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^8≤2^8*s^7) :
    x+1<2^22 ∧ s<2^24 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.boundary_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^8)
    (show ((x:ℝ)+1)^8≤2^8*(s:ℝ)^7 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_boundary_even (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^8≤2^4*h^7) :
    x+1<2^20 ∧ h<2^22 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.boundary_band lt same div cap gap
  have d : 2^3*(x+1)^8≤s^7 := by
    rw [←even,mul_pow,show 7=3+4 by decide,pow_add 2,mul_assoc]
    exact Nat.mul_le_mul_left _ descent
  have lower := log_le_log (by positivity : (0:ℝ)<2^3*((x:ℝ)+1)^8)
    (show 2^3*((x:ℝ)+1)^8≤(s:ℝ)^7 by exact_mod_cast d)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  suffices x+1<2^20 ∧ s<2^23 from ⟨this.1,by omega⟩
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

#print axioms gap_boundary
#print axioms gap_boundary_first
#print axioms gap_boundary_second
#print axioms gap_boundary_even

end ErdosWoods.Three
