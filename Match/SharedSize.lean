import Match.SharedDichotomy
import Match.RadicalWeighted

/-! # Lower bounds on the common part needed to distinguish two partners -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 6000
noncomputable section
namespace ErdosWoods.Three.SharedExcess
open Benelux Real Comparison.Orders
open private log_high from Match.HighAverage
variable {x y H : ℕ}

theorem lower (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^49≤x+1) :
    let X := x+1
    let E := tenExcess X (y+1)
    let P := highPart X (y+1)
    0.59699*log X < log E + 68.4*log 2 ∧
    166904.9*log X ≤ 271162*log E + 22515458*log 2 ∧
    0.6641*log X < log E + 0.257*log P + 72.3*log 2 := by
  intro X E P
  have xp : 0<X := by unfold X;omega
  have ep : 0<E := tenExcess_pos (by omega)
  have pp : 0<P := highPart_pos _ _
  obtain ⟨s,lo,gap,d,arith,_⟩ := high_data lt same div
  have sp : 0<s := by omega
  have paid : (x+1)*P^9*E ∣ y+1 := highPart_excess xp (by omega) (div 1 (by decide))
  have b := (log_high lt same div ep pp (tenExcess_cap _ _) gap d lo paid arith).2
  rw [←Nat.cast_succ] at b
  refine ⟨?_,b,(RadicalExcess.logs lt same div gap (by omega)).1⟩
  have h := NineExcess.cost lt same div gap (by omega)
  rw [←Nat.cast_succ] at h
  change 8104021345108*log s ≤ 2707421172194*log X +
    820410560028*log E + 160760000000000 at h
  have a := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^4)
    (show (X:ℝ)^4≤3^2*(E:ℝ)^2*(s:ℝ)^7 by
      exact_mod_cast (show X^4≤3^2*E^2*s^7 from arith))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  rcases match_excess_dichotomy lt same div gap high with small|wide
  · have z := log_le_log (by positivity : (0:ℝ)<3*(s:ℝ))
      (show 3*(s:ℝ)≤2^7*(E:ℝ) by exact_mod_cast
        (show 3*s≤2^7*E from small))
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith only [a,h,z,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9]
  have z := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^2)
    (show (X:ℝ)^2≤E*(s:ℝ)^3 by exact_mod_cast wide)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  linarith only [h,z,l,log_two_gt_d9]

theorem upper {s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^49≤x+1) (sub : H∣highPart (x+1) (y+1)) :
    log s + 1.0137*log H ≤ 0.59699*log (x+1:ℕ) + 31.728*log 2 := by
  have hp := Nat.pos_of_dvd_of_pos sub (highPart_pos _ _)
  have a := ConcentratedSupport.ninth_cost lt same div gap (by omega)
    (sub.trans (highPart_dvd _ _)) ((Nat.mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow_of_dvd sub 9)).trans (highPart_ninth (by omega) (by omega) (div 1 (by decide))))
  rw [←Nat.cast_succ] at a
  have h := log_nonneg (show (1:ℝ)≤H by exact_mod_cast hp)
  have l := log_nonneg (show (1:ℝ)≤(↑(x+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos x)
  linarith only [a,h,l,log_two_gt_d9]

#print axioms lower
#print axioms upper
end ErdosWoods.Three.SharedExcess
