import Match.HighMass

/-!
# Weighing the tenfold primes together

For the selected part P of X the corresponding part of Y is P¹⁰E.
Thus P^j < E is a lower bound of 10+j on the weighted average
valuation ratio at those primes, with weights v_p(X) log p.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders
variable {x y : ℕ}

private theorem log_high {s P E : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (ep : 0<E) (pp : 0<P) (cap : y+1∣E*(x+1)^10)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (d : P^2∣s-2) (lo : 1155≤s)
    (paid : (x+1)*P^9*E∣y+1) (arith : (x+1)^4≤9*E^2*s^7) :
    271162*log P ≤ 53631.3*log ((x:ℝ)+1) + 3160971*log 2 ∧
    166904.9*log ((x:ℝ)+1) ≤ 271162*log E + 22515458*log 2 := by
  have height := high_long_height_tight lt same div cap ep
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have q := log_le_log (by positivity : (0:ℝ)<(P:ℝ)^2)
    (show (P:ℝ)^2≤s by exact_mod_cast
      (Nat.le_of_dvd (by omega : 0<s-2) d).trans (Nat.sub_le s 2))
  have g := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)*(P:ℝ)^9*E)
    (show ((x:ℝ)+1)*(P:ℝ)^9*E≤(y:ℝ)+1 by
      exact_mod_cast Nat.le_of_dvd (by omega : 0<y+1) paid)
  have a := log_le_log (by positivity : (0:ℝ)<((x:ℝ)+1)^4)
    (show ((x:ℝ)+1)^4≤9*(E:ℝ)^2*(s:ℝ)^7 by exact_mod_cast arith)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    show (9:ℝ)=3^2 by norm_num,log_pow,log_pow,log_pow,log_pow] at a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at g
  rw [log_pow] at q
  norm_num only [Nat.cast_ofNat] at g q a
  constructor <;> linarith only [height,mul,q,g,a,log_two_gt_d9,log_three_lt_d9]

theorem match_high_upper (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let P := highPart X Y
    let E := tenExcess X Y
    P^45*E^5 < 2^147*X^13 ∧ P^5 < 2^59*X := by
  let P := highPart (x+1) (y+1)
  let E := tenExcess (x+1) (y+1)
  have paid : (x+1)*P^9*E ∣ y+1 := highPart_excess (by omega) (by omega) (div 1 (by decide))
  have ep : 0<E := tenExcess_pos (by omega)
  have pp : 0<P := highPart_pos _ _
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((x+1)^5))
    calc
      _ = ((x+1)*P^9*E)^5 := by ring
      _ ≤ (y+1)^5 := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) paid) _
      _ < 2^147*(x+1)^18 := match_power same
      _ = _ := by ring
  obtain ⟨s,lo,gap,d,arith,_⟩ := high_data lt same div
  have bound := (log_high lt same div ep pp (tenExcess_cap _ _) gap d lo paid arith).1
  have up : (P:ℝ)^5 < 2^59*((x:ℝ)+1) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [bound,log_nonneg (by norm_num : (1:ℝ)≤(x:ℝ)+1),log_two_gt_d9]
  exact_mod_cast up

theorem match_high_average (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    let X := x+1
    let Y := y+1
    let P := highPart X Y
    let E := tenExcess X Y
    (2^227≤X → P<E) ∧ (2^484≤X → P^2<E) ∧ (2^5324≤X → P^3<E) := by
  let P := highPart (x+1) (y+1)
  let E := tenExcess (x+1) (y+1)
  have ep : 0<E := tenExcess_pos (by omega)
  have pp : 0<P := highPart_pos _ _
  have paid : (x+1)*P^9*E ∣ y+1 := highPart_excess (by omega) (by omega) (div 1 (by decide))
  obtain ⟨s,lo,gap,d,arith,_⟩ := high_data lt same div
  obtain ⟨u,w⟩ := log_high lt same div ep pp (tenExcess_cap _ _) gap d lo paid arith
  have at_least (k : ℕ) (ge : 2^k≤x+1) : (k:ℝ)*log 2≤log ((x:ℝ)+1) := by
    rw [←log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast ge)
  have improve (j : ℕ) (z : (j:ℝ)*log P<log E) : P^j<E := by
    rw [←log_pow] at z
    exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp z
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · change P<E
    rw [←pow_one P]
    apply improve
    have b := at_least 227 h
    norm_num only [Nat.cast_ofNat,Nat.cast_one] at b ⊢
    linarith only [b,u,w,log_two_gt_d9]
  · apply improve
    have b := at_least 484 h
    norm_num only [Nat.cast_ofNat] at b ⊢
    linarith only [b,u,w,log_two_gt_d9]
  · apply improve
    have b := at_least 5324 h
    norm_num only [Nat.cast_ofNat] at b ⊢
    linarith only [b,u,w,log_two_gt_d9]

#print axioms match_high_upper
#print axioms match_high_average
end ErdosWoods.Three
