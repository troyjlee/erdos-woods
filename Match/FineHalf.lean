import Match.FineGap

/-! # The half-integer cap with a supplied bound on the smaller center or the descent -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison.Orders Real

variable {x y s : ℕ}

private theorem half_early (lo : 1000≤x)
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

private theorem half_band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^2∣(x+1)^19)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 ∧
    (3*log ((y:ℝ)+1) ≤ 10*log ((x:ℝ)+1)+48*log 2 ∨
     2267966638061*log ((y:ℝ)+1) ≤ 8012818135541*log ((x:ℝ)+1)+17568407000000) := by
  obtain ⟨pos,_,mul,_⟩ := FinePair.band lt same div (by decide : 0<2)
    FinePair.halfFits cap gap
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  refine ⟨pos,mul,?_⟩
  by_cases early : y<3*2^72 ∨ y<5^11*(x+2)
  · have ten : y+1∣(x+1)^10 := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
      rw [←pow_mul]
      exact cap.trans (pow_dvd_pow _ (by decide))
    exact .inl (half_early (dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide)))
      same ten early)
  push Not at early
  right
  have z := FinePair.major hx same FinePair.halfFits cap early.1 early.2
  norm_num at z
  exact z

theorem gap_half_small (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^2∣(x+1)^19)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (small : x+1<2^32) : s^3<2^56*(x+1) := by
  obtain ⟨pos,mul,hi⟩ := half_band lt same div cap gap
  have upper := log_lt_log (by positivity : (0:ℝ)<x+1)
    (show (x:ℝ)+1<2^32 by exact_mod_cast small)
  rw [log_pow] at upper
  refine (FinePair.bounds (x:=x) (j:=32) (k:=56) pos upper ?_).2
  norm_num only [Nat.cast_ofNat] at upper ⊢
  rcases hi with hi|hi <;> linarith only [hi,mul,upper,log_two_gt_d9]

theorem gap_half_descent (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^2∣(x+1)^19)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^96≤2^160*s^89) : x+1<2^26 ∧ s^3<2^53*(x+1) := by
  obtain ⟨pos,mul,hi⟩ := half_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^96)
    (show ((x:ℝ)+1)^96≤2^160*(s:ℝ)^89 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  apply FinePair.bounds pos <;> norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with hi|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

#print axioms gap_half_small
#print axioms gap_half_descent
end ErdosWoods.Three
