import Match.FineHeight

/-!
# Heights and gap bounds from fractional center caps

Two rows at index sixteen have a larger height exponent than at index
fifty, but their smaller additive constant improves the intersection
with the arithmetic lower bound X⁷³ < 2³⁷Y¹⁹. We use the rows at index
eight to cover the interval below the index-sixteen threshold.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison.Orders Real

variable {x y s q r : ℕ}

namespace FinePair

private theorem multiplier (lo : 1000≤x) (lt : x<y)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1) + log 2 + 1/200 := by
  have h := Nat.mul_le_mul_right s (show 200*(x+1)^3 ≤ 201*(x*(x+1)*(x+2)) by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    zify
    linarith only [Nat.cast_nonneg (α:=ℤ) k, sq_nonneg (k:ℤ),
      pow_nonneg (Nat.cast_nonneg (α:=ℤ) k) 3])
  have g : 100*s*(x+1)^3 < 201*(y+1) := by
    linarith only [h,gap,Nat.sub_add_cancel lt.le,Nat.zero_le x]
  have pos : 0<s := by
    by_contra! bad
    rw [show s=0 by omega,mul_zero] at gap
    omega
  have cmp : (s:ℝ)*((x:ℝ)+1)^3 < ((y:ℝ)+1)*2*(201/200) := by
    have f : 100*(s:ℝ)*((x:ℝ)+1)^3 < 201*((y:ℝ)+1) := by exact_mod_cast g
    linarith only [f]
  have z := log_lt_log (by positivity) cmp
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at z
  linarith only [z,log_le_sub_one_of_pos (by positivity : (0:ℝ)<201/200)]

private theorem early (lo : 1000≤x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^10)
    (small : y<3*2^72 ∨ y<5^11*(x+2)) :
    3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+55*log 2 := by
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
  linarith only [h,log_two_gt_d9,log_three_lt_d9,middle (by omega) same cap big wide]

theorem band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pos : 0<q)
    (fit : Fits q 2278820833224 268623843146 r)
    (cap : (y+1)^q∣(x+1)^(9*q+1))
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ 73*log ((x:ℝ)+1) < 37*log 2+19*log ((y:ℝ)+1) ∧
    log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 ∧
    (3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+55*log 2 ∨
    (2007507133450+(r:ℝ))*log ((y:ℝ)+1) ≤
      (7752358630930+(r:ℝ))*log ((x:ℝ)+1)+17568407000000) := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have m := div 1 (by decide)
  have n := div 2 (by decide)
  have start := dividing_start hx lt same l m n
  have ten : y+1∣(x+1)^10 := by
    apply (Nat.pow_dvd_pow_iff pos.ne').mp
    rw [←pow_mul]
    exact cap.trans (pow_dvd_pow _ (by omega))
  have sg : 0<s := by
    by_contra! bad
    rw [show s=0 by omega,mul_zero] at gap
    omega
  have cmp : ((x:ℝ)+1)^73 < 2^37*((y:ℝ)+1)^19 := by
    exact_mod_cast (Dividing.Tenth.center_lower hx lt same l m n gap ten).2
  have low := log_lt_log (by positivity) cmp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at low
  norm_num only [Nat.cast_ofNat] at low
  refine ⟨sg,low,multiplier start lt gap,?_⟩
  by_cases small : y<3*2^72 ∨ y<5^11*(x+2)
  · exact .inl (early start same ten small)
  push Not at small
  exact .inr (major hx same fit cap small.1 small.2)

theorem bounds {j k : ℕ} (pos : 0<s) (h : log ((x:ℝ)+1) < j*log 2)
    (u : 3*log s < k*log 2+log ((x:ℝ)+1)) :
    x+1<2^j ∧ s^3<2^k*(x+1) := by
  have a : (x:ℝ)+1 < 2^j := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  have b : (s:ℝ)^3<2^k*((x:ℝ)+1) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

end FinePair

theorem gap_unital (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^47 ∧ s^3<2^69*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.band lt same div (by decide : 0<1)
    FinePair.unitalFits (show (y+1)^1∣(x+1)^(9*1+1) by simpa using cap) gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at hi ⊢ <;>
    rcases hi with hi|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_half (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^2∣(x+1)^19)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^43 ∧ s^3<2^62*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.band lt same div (by decide : 0<2)
    FinePair.halfFits cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at hi ⊢ <;>
    rcases hi with hi|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_third (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^28)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^42 ∧ s^3<2^61*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.band lt same div (by decide : 0<3)
    FinePair.thirdFits cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at hi ⊢ <;>
    rcases hi with hi|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

theorem gap_quarter (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^4∣(x+1)^37)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    x+1<2^42 ∧ s^3<2^60*(x+1) := by
  obtain ⟨pos,low,mul,hi⟩ := FinePair.band lt same div (by decide : 0<4)
    FinePair.quarterFits cap gap
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at hi ⊢ <;>
    rcases hi with hi|hi <;> linarith only [low,mul,hi,log_two_gt_d9]

#print axioms gap_quarter
end ErdosWoods.Three
