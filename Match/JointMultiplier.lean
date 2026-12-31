import Match.TwoNear

/-!
# A joint bound for the multiplier and the tenfold part of the center

The spectral cost of E is offset by P⁹E dividing V. Keeping this
dependence instead of estimating P and s separately saves a power of P.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1600
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

theorem match_multiplier {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    let X := x+1
    let P := highPart X (y+1)
    (s*P)^5 < 2^176*X^3 ∧ (2^260≤X → 32*s*P^2<X) ∧ (2^324≤X → 2^95*s*P<X) := by
  intro X P
  let Y := y+1
  let E := tenExcess X Y
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have ep : 0<E := tenExcess_pos yp
  have pp : 0<P := highPart_pos _ _
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have lp := log_nonneg (show (1:ℝ)≤P by exact_mod_cast pp)
  obtain ⟨sp,g⟩ := FinePair.excess_multiplier lt same div gap
  have h := high_long_height_tight lt same div (tenExcess_cap _ _) ep
  rw [←Nat.cast_succ,←Nat.cast_succ] at h g
  change log s+3*log X ≤ log Y+log 2+1/200 at g
  change log Y ≤ 3.332993*log X+21.283+0.10166*log E at h
  have paid : X*P^9*E∣Y := highPart_excess xp yp (div 1 (by decide))
  have z := log_le_log (by positivity : (0:ℝ)<X*(P:ℝ)^9*E)
    (show (X:ℝ)*P^9*E≤Y by exact_mod_cast Nat.le_of_dvd yp paid)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  have mul : (s*P)^5<2^176*X^3 := by
    have a : ((s:ℝ)*P)^5<2^176*(X:ℝ)^3 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [l,lp,g,h,z,log_two_gt_d9]
    exact_mod_cast a
  refine ⟨mul,?_,?_⟩
  · intro high
    have b : P^5<2^59*X := (match_high_upper lt same div).2
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    calc
      (32*s*P^2)^5 = 2^25*((s*P)^5*P^5) := by ring
      _ < 2^25*((2^176*X^3)*(2^59*X)) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_lt_of_le mul b.le (by positivity)) (by decide)
      _ = 2^260*X^4 := by ring
      _ ≤ X*X^4 := Nat.mul_le_mul_right _ high
      _ = X^5 := by ring
  intro high
  have big := log_le_log (by positivity : (0:ℝ)<2^324)
    (show (2:ℝ)^324≤X by exact_mod_cast high)
  rw [log_pow] at big
  have a : 2^95*(s:ℝ)*P<X := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat] at big ⊢
    linarith only [big,lp,g,h,z,log_two_gt_d9]
  exact_mod_cast a

#print axioms match_multiplier
end ErdosWoods.Three
