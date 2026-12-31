import Match.FineThird
import Three.BeneluxDivisorParity

/-!
# Strict tenfold cap on the center

Dropping one from the available center exponent allows us to charge
one ninth of the full radical coefficient to each unit of growth.
For an odd multiplier we also use the three powers of two saved by
taking the radical of the endpoint product, which is divisible by 16.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y s h : ℕ}

namespace FinePair

open private fifth_early from Match.FineSeventh


private theorem local_ten_strict {u v : ℕ} (hv : v<10*u) :
    253202314802*v + 2278820833224 ≤
      (2278820833224+253202314802)*u + 268623843146*min (v-1) 8 := by
  omega

theorem ten_of_local {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors)
    (cap : ∀ p : ℕ, p.Prime → p∣X → Y.factorization p < 10*X.factorization p) :
    Y∣X^10 := by
  apply (Nat.factorization_le_iff_dvd hy.ne' (pow_ne_zero _ hx.ne')).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hv : Y.factorization p = 0
  · exact hv.le.trans (Nat.zero_le _)
  have hp : p∈Y.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hv
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
  exact (cap p pr dv).le

theorem middle_ten_strict {X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors)
    (cap : ∀ p : ℕ, p.Prime → p∣X → Y.factorization p < 10*X.factorization p) :
    253202314802*log Y + 2278820833224*log (rad X) ≤
      (2278820833224+253202314802)*log X + 268623843146*allRepeated 8 Y := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      253202314802*((Y.factorization p:ℝ)*log p)+2278820833224*log p ≤
        (2278820833224+253202314802)*((X.factorization p:ℝ)*log p)+
        268623843146*((min (Y.factorization p-1) 8:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have z := local_ten_strict (cap p pr dv)
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at w
    linarith only [w]
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total

private theorem log_rad_sixteen {n : ℕ} (h : 0<n) (div : 16 ∣ n) :
    log (rad n) + 3 * log 2 ≤ log (n:ℝ) := by
  obtain ⟨k,rfl⟩ := div
  have dv : rad (16*k) ∣ 2*k := by
    refine prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    rcases pr.dvd_mul.mp d with e|e
    · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow (show p ∣ 2^4 from e)) k
    · exact dvd_mul_of_dvd_right e 2
  have le : rad (16*k) * 8 ≤ 16*k :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega : 0 < 2*k) dv))
      (by omega)
  have pos := pos_rad (16*k)
  have step : log (rad (16*k) * (2:ℝ)^3) ≤ log ((16*k : ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast le)
  rwa [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at step

theorem high_ten_strict (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (centerDiv : x+1∣y+1) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    2260709448252*log ((y:ℝ)+1) ≤ 8005560945732*log ((x:ℝ)+1)+17568407000000 ∧
    (s%2=1 → 2260709448252*log ((y:ℝ)+1) ≤ 8005560945732*log ((x:ℝ)+1)+15300000000000) := by
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := middle_ten_strict (by omega) (by omega) (same 1 (by decide)) cap
  rw [Nat.cast_succ,Nat.cast_succ] at w
  constructor
  · rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
      linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]
  intro odd
  have z := (log_rad_sixteen (by positivity : 0<x*(x+2))
    (Dividing.Nine.sixteen_endpoints hx lt same centerDiv gap odd)).trans (upper_end hx)
  rcases ends hx same wide with ⟨_,rep⟩|⟨_,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

theorem ten_strict_band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ 73*log ((x:ℝ)+1)<37*log 2+19*log ((y:ℝ)+1) ∧
    log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 ∧
    ((3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+48*log 2 ∧ log s < 23*log 2) ∨
     2260709448252*log ((y:ℝ)+1) ≤ 8005560945732*log ((x:ℝ)+1)+17568407000000 ∧
     (s%2=1 → 2260709448252*log ((y:ℝ)+1) ≤ 8005560945732*log ((x:ℝ)+1)+15300000000000)) := by
  have ten := ten_of_local (by omega) (by omega) (same 1 (by decide)) cap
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
  exact .inr (high_ten_strict hx lt same cap (div 1 (by decide)) gap early.1 early.2)

end FinePair

open private FinePair.boundary_bits from Match.FineThird

theorem gap_ten_strict (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^44 ∧ s^3<2^64*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.ten_strict_band lt same div cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] <;>
    rcases hi with ⟨hi,_⟩|⟨hi,_⟩ <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_ten_strict_first (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^48≤2^80*s^49) :
    x+1<2^32 ∧ s<2^30 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.ten_strict_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^48)
    (show ((x:ℝ)+1)^48≤2^80*(s:ℝ)^49 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|⟨hi,_⟩ <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_ten_strict_second (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^16≤2^16*s^15) :
    x+1<2^26 ∧ s<2^26 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.ten_strict_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^16)
    (show ((x:ℝ)+1)^16≤2^16*(s:ℝ)^15 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|⟨hi,_⟩ <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_ten_strict_odd (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (odd : s%2=1) (descent : (x+1)^16≤2^16*s^15) :
    x+1<2^23 ∧ s<2^23 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.ten_strict_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^16)
    (show ((x:ℝ)+1)^16≤2^16*(s:ℝ)^15 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|⟨_,hi⟩ <;>
      first | linarith only [hi,mul,lower,log_two_gt_d9] | linarith only [hi odd,mul,lower,log_two_gt_d9]

theorem gap_ten_strict_even (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : ∀ p : ℕ, p.Prime → p∣x+1 →
      (y+1).factorization p < 10*(x+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^16≤2^16*h^15) :
    x+1<2^24 ∧ h<2^24 := by
  obtain ⟨pos,_,mul,hi⟩ := FinePair.ten_strict_band lt same div cap gap
  have d : (x+1)^16≤2*s^15 := by
    rw [←even,mul_pow,←mul_assoc]
    exact descent
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^16)
    (show ((x:ℝ)+1)^16≤2*(s:ℝ)^15 by exact_mod_cast d)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at lower
  suffices x+1<2^24 ∧ s<2^25 from ⟨this.1,by omega⟩
  apply FinePair.boundary_bits pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with ⟨_,hi⟩|⟨hi,_⟩ <;> linarith only [hi,mul,lower,log_two_gt_d9]

#print axioms gap_ten_strict
#print axioms gap_ten_strict_first
#print axioms gap_ten_strict_second
#print axioms gap_ten_strict_odd
#print axioms gap_ten_strict_even
end ErdosWoods.Three
