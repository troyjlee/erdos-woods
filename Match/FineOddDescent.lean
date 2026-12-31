import Match.FineSeventh
open private ErdosWoods.Three.FinePair.fifth_band from Match.FineSeventh

/-!
# Gap bounds with two descent inequalities at center cap 48/5

We combine the height comparison with a lower bound on the logarithm of
the gap multiplier. In the even case 2h=s converts X²⁰ ≤ 2¹⁰h¹⁷ to
2⁷X²⁰ ≤ s¹⁷, where X is the smaller center.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Real
variable {x y s h : ℕ}

private theorem multiplier_bits {n : ℕ} (pos : 0<s) (lt : log s < (n:ℝ)*log 2) :
    s<2^n := by
  have b : (s:ℝ)<2^n := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow]
  exact_mod_cast b

theorem gap_fifth_odd_all (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^48≤2^80*s^49) :
    (x+1<2^31 ∧ s^3<2^56*(x+1)) ∧ s<2^29 := by
  obtain ⟨pos,_,mul,hi⟩ := ErdosWoods.Three.FinePair.fifth_band lt same div cap gap
  have lower := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^48)
    (show ((x:ℝ)+1)^48≤2^80*(s:ℝ)^49 by exact_mod_cast descent)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  refine ⟨FinePair.bounds pos ?_ ?_, multiplier_bits pos ?_⟩ <;>
    norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with hi|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_fifth_odd (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (descent : (x+1)^48≤2^80*s^49) :
    x+1<2^31 ∧ s<2^29 := by
  obtain ⟨⟨a,_⟩,b⟩ := gap_fifth_odd_all lt same div cap gap descent
  exact ⟨a,b⟩

theorem gap_fifth_even_all (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^20≤2^10*h^17) :
    (x+1<2^20 ∧ s^3<2^52*(x+1)) ∧ h<2^23 := by
  obtain ⟨pos,_,mul,hi⟩ := ErdosWoods.Three.FinePair.fifth_band lt same div cap gap
  have d : 2^7*(x+1)^20≤s^17 := by
    rw [←even,mul_pow,show 17=7+10 by decide,pow_add 2,mul_assoc]
    exact Nat.mul_le_mul_left _ descent
  have lower := log_le_log (by positivity : (0:ℝ)<2^7*((x:ℝ)+1)^20)
    (show 2^7*((x:ℝ)+1)^20≤(s:ℝ)^17 by exact_mod_cast d)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lower
  suffices (x+1<2^20 ∧ s^3<2^52*(x+1)) ∧ s<2^24 from ⟨this.1,by omega⟩
  refine ⟨FinePair.bounds pos ?_ ?_, multiplier_bits pos ?_⟩ <;>
    norm_num only [Nat.cast_ofNat] at lower ⊢ <;>
    rcases hi with hi|hi <;> linarith only [hi,mul,lower,log_two_gt_d9]

theorem gap_fifth_even (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^5∣(x+1)^48)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (even : 2*h=s) (descent : (x+1)^20≤2^10*h^17) :
    x+1<2^20 ∧ h<2^23 := by
  obtain ⟨⟨a,_⟩,b⟩ := gap_fifth_even_all lt same div cap gap even descent
  exact ⟨a,b⟩

#print axioms gap_fifth_odd
#print axioms gap_fifth_even

end ErdosWoods.Three
