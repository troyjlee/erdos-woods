import Match.Power

/-!
# Valuation growth with a prescribed power cap

When Y divides X^(h+1), a prime with exponents u,v in X,Y satisfies
5v + 5h ≤ 5(h+1)u + h min(v−1,5), as soon as h ≥ 5 and u ≥ 1.
The corresponding sum of logarithms loses at most 5 log 6 on removing
the two exceptional primes from the repeated-factor term.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Finset Real

private theorem capped_term {u v h k : ℕ} (hu : 1 ≤ u) (hh : k ≤ h)
    (cap : v ≤ (h+1)*u) :
    k*v+k*h ≤ k*(h+1)*u+h*min (v-1) k := by
  rcases le_total k (v-1) with high|low
  · rw [min_eq_right high]
    linarith only [Nat.mul_le_mul_left k cap]
  rw [min_eq_left low]
  linarith only [Nat.mul_le_mul_left k (Nat.mul_le_mul_left (h+1) hu),
    Nat.mul_le_mul_right (v-1) hh, Nat.mul_le_mul_left k (by omega : v ≤ 1+(v-1))]

theorem all_repeated_upper (k Y : ℕ) :
    allRepeated k Y ≤ repeated k Y + k * (log 2 + log 3) := by
  have term (p : ℕ) (hp : p ∈ Y.primeFactors) :
      (min (Y.factorization p-1) k : ℕ) * log p ≤
      (Rates.repeats k p (Y.factorization p) : ℝ) * log p +
      (if p=2 then k * log 2 else 0) + (if p=3 then k * log 3 else 0) := by
    by_cases high : 5 ≤ p
    · have two : p ≠ 2 := by omega
      have three : p ≠ 3 := by omega
      simp [Rates.repeats,high,two,three]
    have pr := Nat.prime_of_mem_primeFactors hp
    have two := pr.two_le
    have four : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    have w := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (min_le_right (Y.factorization p-1) k))
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;>
      simpa [Rates.repeats] using w
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq'] at total
  have two : (if 2∈Y.primeFactors then k * log 2 else 0) ≤ k * log 2 := by
    split <;> first | exact le_rfl | positivity
  have three : (if 3∈Y.primeFactors then k * log 3 else 0) ≤ k * log 3 := by
    split <;> first | exact le_rfl | positivity
  unfold allRepeated repeated
  linarith only [total,two,three]

theorem capped_full_k {X Y h k : ℕ} (hx : 0<X) (hy : 0<Y) (hh : k≤h)
    (same : X.primeFactors = Y.primeFactors) (cap : Y∣X^(h+1)) :
    k*log Y + k*h*log (rad X) ≤ k*(h+1:ℝ)*log X +
      h*allRepeated k Y := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      k*((Y.factorization p:ℝ)*log p) + k*h*log p ≤
      k*(h+1:ℝ)*((X.factorization p:ℝ)*log p) +
      h*((min (Y.factorization p-1) k:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd hy.ne' (pow_ne_zero _ hx.ne')).mpr cap p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    have z := capped_term (pr.factorization_pos_of_dvd hx.ne' dv) hh le
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at a
    linarith only [a]
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total

theorem capped_full {X Y h : ℕ} (hx : 0<X) (hy : 0<Y) (hh : 5≤h)
    (same : X.primeFactors = Y.primeFactors) (cap : Y∣X^(h+1)) :
    5*log Y + 5*h*log (rad X) ≤ 5*(h+1:ℝ)*log X +
      h*allRepeated 5 Y := by
  exact capped_full_k hx hy hh same cap

theorem capped_logs {X Y h : ℕ} (hx : 0<X) (hy : 0<Y) (hh : 5≤h)
    (same : X.primeFactors = Y.primeFactors) (cap : Y∣X^(h+1)) :
    5*log Y + 5*h*log (rad X) ≤ 5*(h+1:ℝ)*log X +
      h*(repeated 5 Y + 5*(log 2+log 3)) := by
  have total := capped_full hx hy hh same cap
  have w := mul_le_mul_of_nonneg_left (all_repeated_upper 5 Y) (Nat.cast_nonneg (α:=ℝ) h)
  rw [Nat.cast_ofNat] at w
  exact total.trans (add_le_add le_rfl w)

#print axioms capped_logs
end ErdosWoods.Three
