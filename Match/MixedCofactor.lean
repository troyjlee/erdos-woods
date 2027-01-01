import Match.MixedThreshold

/-! # Bounds on the prime-power cofactor from the shifted multiplier -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1800
noncomputable section
namespace ErdosWoods.Three
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
open ConcentratedSupport
variable {x y p j W s : ℕ}

namespace Mixed

theorem short_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) :
    492536020066*log ((x:ℝ)+1) + 18102421646523*log s <
      6920475862377*(2*log (singlePart (y+1)) + log (matchedLayer (x+1) (y+1) 1 2)) +
        453004000000000*log 2 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap big
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready doubleValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,doubleRates,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  obtain ⟨a,b,_,_⟩ := counts lt same div gap
  norm_num only [Nat.cast_succ] at a b
  obtain ⟨_,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,a,b,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

end Mixed

/-- In the absence of a simple neutral prime, both the centre and the
multiplier force simple primes in W. The extracted product consists of
the primes of exact type (1,2). -/
theorem mixed_gap_cofactor (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (jump : 2≤j)
    (v : y+1=(x+1)*(p^j*W)) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) (absent : singlePart (y+1)=1) :
    let T := matchedLayer (x+1) (y+1) 1 2
    T∣singlePart W ∧ (x+1)^5 < 2^1553*T^23 ∧ s^5 < 2^122*T^2 ∧
      s<2^38 ∧ highPart (x+1) (y+1)<1155 := by
  let T := matchedLayer (x+1) (y+1) 1 2
  have tp : 0<T := Mixed.pos _ _ _ _
  have nt := log_nonneg (by exact_mod_cast tp : (1:ℝ)≤T)
  have divT : T∣singlePart W := Mixed.cofactor (by omega) (by omega) hp jump v
  have upper := Mixed.short_cost lt same div gap big
  have other := Mixed.simple_cost lt same div gap big
  rw [absent,Nat.cast_one,log_one] at upper other
  have low := log_le_log (by positivity : (0:ℝ)<2^25)
    (show (2:ℝ)^25≤(x:ℝ)+1 by exact_mod_cast big)
  rw [log_pow,Nat.cast_ofNat] at low
  have lo := (gap_floor lt same div gap).2
  have ps : 0<s := by omega
  have ep := Mixed.gap_log lt same div gap
  have three := log_le_log (by norm_num : (0:ℝ)<3)
    (show (3:ℝ)≤highPart (x+1) (y+1) by exact_mod_cast (match_high_split lt same div).1)
  unfold T at nt
  refine ⟨divT,?_,?_,?_,?_⟩
  · have u : ((x:ℝ)+1)^5 < 2^1553*(T:ℝ)^23 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      unfold T
      linarith only [other,log_floor lo,nt,log_two_gt_d9]
    exact_mod_cast u
  · have u : (s:ℝ)^5 < 2^122*(T:ℝ)^2 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      unfold T
      linarith only [upper,low,nt,log_two_gt_d9]
    exact_mod_cast u
  · have u : (s:ℝ) < 2^38 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,Nat.cast_ofNat]
      linarith only [upper,low,ep,three,log_three_gt_d9,log_two_gt_d9,log_two_lt_d9]
    exact_mod_cast u
  have pp := (match_simple_high lt same div).1
  rw [absent,one_pow,mul_one] at pp
  by_contra! h
  exact pp.not_ge (Nat.pow_le_pow_left h 7)

#print axioms mixed_gap_cofactor
end ErdosWoods.Three
