import Match.TwoSeparation
import Match.ConcentratedSupportCut

/-! # The joint bound with nine repeated layers -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 800
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

theorem match_multiplier_ninth {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (high : 2^61≤x+1) :
    let X := x+1
    let P := highPart X (y+1)
    (s*P)^5 < 2^158*X^3 ∧ (2^324≤X → 2^98*s*P<X) := by
  intro X P
  have xp : 0<X := by unfold X;omega
  have pp : 0<P := highPart_pos _ _
  have sp := (FinePair.excess_multiplier lt same div gap).1
  have lp := log_nonneg (show (1:ℝ)≤P by exact_mod_cast pp)
  have h := ConcentratedSupport.ninth_cost lt same div gap (by omega)
    (highPart_dvd _ _) (highPart_ninth xp (by omega : 0<y+1) (div 1 (by decide)))
  rw [←Nat.cast_succ] at h
  change 7283610785080*log s + 7383695040252*log P ≤
    4348242292250*log X + 160180000000000 at h
  constructor
  · have big := log_le_log (by positivity : (0:ℝ)<2^61)
      (show (2:ℝ)^61≤X by exact_mod_cast high)
    rw [log_pow] at big
    have a : ((s:ℝ)*P)^5<2^158*(X:ℝ)^3 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      norm_num only [Nat.cast_ofNat] at big ⊢
      linarith only [lp,h,big,log_two_gt_d9]
    exact_mod_cast a
  intro huge
  have big := log_le_log (by positivity : (0:ℝ)<2^324)
    (show (2:ℝ)^324≤X by exact_mod_cast huge)
  rw [log_pow] at big
  have a : 2^98*(s:ℝ)*P<X := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat] at big ⊢
    linarith only [big,lp,h,log_two_gt_d9]
  exact_mod_cast a

#print axioms match_multiplier_ninth
end ErdosWoods.Three
