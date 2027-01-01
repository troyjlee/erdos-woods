import Match.PrimeGapReduce
import Match.RepeatedCofactorSmall

/-!
# A prime of exponent one outside a prime-power quotient

If all primes away from p were repeated, the spectral comparison
would make the gap multiplier too small for the finite tests. This
argument has no size restriction and allows any number of primes.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1200
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.PrimeGap
open Real Benelux ConcentratedSupport RepeatedCofactor

variable {x y p j s : ℕ}

theorem neutral (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j)
    (cert : p<2900 → SmallGap.clear p=true) :
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  obtain ⟨s,lo,gap,pay,_⟩ := high_data lt same div
  obtain ⟨small,medium,big,wide⟩ := bounds lt same div hp v gap cert
  obtain ⟨dp,sel,_⟩ := jump lt same div hp v
  by_contra! absent
  have lone (r : ℕ) (hr : r.Prime) (one : (x+1).factorization r=1) :
      r∣p ∧ 4≤(y+1).factorization r := by
    by_cases eq : r=p
    · subst r
      exact ⟨dvd_refl _,by omega⟩
    apply False.elim
    apply absent r hr eq one
    rw [v,Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply,hp.factorization_pow,one,Finsupp.single_eq_of_ne eq,add_zero]
  rcases lt_or_ge (x+1) (2^200) with low|high
  · have cost := local_cost_of_height (B:=1) (by decide) (one_dvd _) lt same div gap big wide
      (fun r _ _ h => False.elim (h (by simp))) (fun r hr _ one => (lone r hr one).2)
    rw [Nat.cast_one,log_one] at cost
    have floor := log_le_log (by positivity : (0:ℝ)<2^23)
      (show (2:ℝ)^23≤s by exact_mod_cast small low)
    rw [log_pow,Nat.cast_ofNat] at floor
    linarith only [floor,cost,log_two_gt_d9,log_centre_nonneg x]
  have pp := (highPart_prime_iff (by omega : 0<x+1) hp).mpr ⟨dp,sel⟩
  have ps : p^2≤s := (Nat.le_of_dvd (by omega : 0<s-2)
    ((pow_dvd_pow_of_dvd pp 2).trans pay)).trans (Nat.sub_le _ _)
  have cost := square_cost lt same div gap (by omega) hp.pos ps
    (fun r h a => (lone r h a).1) (fun r h a => (lone r h a).2)
  have top : x+1<2^307 := by
    by_contra! h
    have e := log_le_log (by positivity : (0:ℝ)<2^307)
      (show (2:ℝ)^307≤(x:ℝ)+1 by exact_mod_cast h)
    rw [log_pow,Nat.cast_ofNat] at e
    linarith only [cost,log_floor lo,e,log_two_gt_d9]
  have e := log_le_log (by positivity : (0:ℝ)<2^200)
    (show (2:ℝ)^200≤(x:ℝ)+1 by exact_mod_cast high)
  have f := log_le_log (by positivity : (0:ℝ)<2^18)
    (show (2:ℝ)^18≤s by exact_mod_cast medium top)
  rw [log_pow,Nat.cast_ofNat] at e f
  linarith only [cost,e,f,log_two_gt_d9]

#print axioms neutral
end ErdosWoods.Three.PrimeGap
