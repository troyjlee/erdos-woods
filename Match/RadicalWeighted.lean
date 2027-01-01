import Match.RadicalShift

/-!
# Joint lower bounds for the tenfold part and the excess

Balancing the two estimates for the shifted gap gives a small price
for the primes of P, even if X is very far from squarefree.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

theorem RadicalExcess.logs {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^25≤x+1) :
    let X := x+1
    let P := highPart X (y+1)
    let E := tenExcess X (y+1)
    0.6641*log X < log E + 0.257*log P + 72.3*log 2 ∧
    log s + 0.2824*log X < log E + 0.33*log P + 92.5*log 2 := by
  intro X P E
  have xp : 0<X := by unfold X;omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  have pp : 0<P := highPart_pos _ _
  obtain ⟨u,lo,e,_,arith,_⟩ := high_data lt same div
  have v := Nat.eq_of_mul_eq_mul_left (show 0<x*(x+1)*(x+2) by
    have : 0<x := by omega
    positivity) (e.symm.trans gap)
  subst u
  obtain ⟨V,q⟩ := div 1 (by decide)
  have sh := RadicalExcess.shifted xp yp (by omega : 2<s) (same 1 (by decide)) q
    (Excess.form lt q (by omega) gap)
  have h := RadicalExcess.cost lt same div gap high
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  rw [←Nat.cast_succ] at h
  rw [←Nat.cast_succ,←Nat.cast_succ] at mul
  have d := log_le_log (by exact_mod_cast (show 0<s-2 by omega) : (0:ℝ)<(↑(s-2:ℕ):ℝ))
    (show (↑(s-2:ℕ):ℝ) ≤ s by exact_mod_cast Nat.sub_le s 2)
  have a := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^4)
    (show (X:ℝ)^4≤3^2*(E:ℝ)^2*(s:ℝ)^7 by
      exact_mod_cast (show X^4≤3^2*E^2*s^7 from arith))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have p := log_nonneg (show (1:ℝ)≤P by exact_mod_cast pp)
  unfold P E at *
  unfold X at *
  constructor <;> linarith only [a,h,sh,mul,d,l,p,log_two_gt_d9,log_three_lt_d9]

theorem match_excess_weighted {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^25≤x+1) :
    let X := x+1
    let P := highPart X (y+1)
    let E := tenExcess X (y+1)
    X^83 < 2^9038*E^125*P^33 ∧ s^39*X^11 < 2^3608*E^39*P^13 := by
  intro X P E
  have xp : 0<X := by unfold X;omega
  have ep : 0<E := tenExcess_pos (by omega)
  have pp : 0<P := highPart_pos _ _
  have sp := (FinePair.excess_multiplier lt same div gap).1
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  have p := log_nonneg (show (1:ℝ)≤P by exact_mod_cast pp)
  obtain ⟨mass,ratio⟩ := RadicalExcess.logs lt same div gap high
  change 0.6641*log X < log E + 0.257*log P + 72.3*log 2 at mass
  change log s + 0.2824*log X < log E + 0.33*log P + 92.5*log 2 at ratio
  constructor
  · have a : (X:ℝ)^83 < 2^9038*(E:ℝ)^125*(P:ℝ)^33 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [mass,l,p,log_two_gt_d9]
    exact_mod_cast a
  have b : (s:ℝ)^39*(X:ℝ)^11 < 2^3608*(E:ℝ)^39*(P:ℝ)^13 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ratio,l,p,log_two_gt_d9]
  exact_mod_cast b

#print axioms match_excess_weighted
end ErdosWoods.Three
