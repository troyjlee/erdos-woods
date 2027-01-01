import Match.ExcessCost

/-! # An integer bound on the gap relative to the entire excess -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 11000
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

theorem match_excess_ratio {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^25≤x+1) :
    let E := tenExcess (x+1) (y+1)
    s^106*(x+1)^23 < 2^10192*E^106 := by
  let X := x+1
  intro E
  have xp : 0<X := by unfold X;omega
  have ep : 0<E := tenExcess_pos (by omega)
  obtain ⟨u,lo,e,_,arith,_⟩ := high_data lt same div
  have v := Nat.eq_of_mul_eq_mul_left (show 0<x*(x+1)*(x+2) by
    have : 0<x := by omega
    positivity) (e.symm.trans gap)
  subst u
  have sp : 0<s := by omega
  have h := NineExcess.cost lt same div gap high
  rw [←Nat.cast_succ] at h
  change 8104021345108*log s ≤ 2707421172194*log X +
    820410560028*log E + 160760000000000 at h
  have a := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^4)
    (show (X:ℝ)^4≤3^2*(E:ℝ)^2*(s:ℝ)^7 by
      exact_mod_cast (show X^4≤3^2*E^2*s^7 from arith))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at a
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have b : (s:ℝ)^106*(X:ℝ)^23<2^10192*(E:ℝ)^106 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at a ⊢
    linarith only [a,h,l,log_two_gt_d9,log_three_lt_d9]
  exact_mod_cast b

theorem NineExcess.transfer {X E s A D F : ℕ}
    (ratio : s^106*X^23<2^10192*E^106)
    (split : E=F*D) (high : 2^392*(A*F)^5≤X) (ap : 0<A) (fp : 0<F) :
    s*A<3^7*D := by
  have pos := Nat.mul_pos ap fp
  have scale : 2^10192≤(3^7)^106*(2^392)^23 := by decide +kernel
  by_contra! bad
  apply ratio.not_ge
  calc
    _ = 2^10192*(F*D)^106 := by rw [split]
    _ ≤ ((3^7)^106*(2^392)^23)*(F*D)^106 := Nat.mul_le_mul_right _ scale
    _ = (3^7*D)^106*((2^392)^23*F^106) := by ring
    _ ≤ (s*A)^106*((2^392)^23*F^106) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad _)
    _ = s^106*((2^392)^23*(A*F)^106) := by ring
    _ ≤ s^106*((2^392)^23*(A*F)^(5*23)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
    _ = s^106*(2^392*(A*F)^5)^23 := by rw [mul_pow (2^392),pow_mul (A*F)]
    _ ≤ s^106*X^23 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)

#print axioms match_excess_ratio
#print axioms NineExcess.transfer
end ErdosWoods.Three
