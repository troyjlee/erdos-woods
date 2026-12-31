import Match.HighCost

/-!
# Primes of the centre that occur exactly once

For X ∣ Y with the same support, every prime appearing exactly once
in Y also occurs exactly once in X. If a prime instead occurs once
in X and at least twice in Y, then it divides the quotient V=Y/X.
The all-dividing gap identity forces such a prime to divide s−2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real

/-- The product of the primes of N occurring with exponent exactly one. -/
def singlePart (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors with N.factorization p=1, p

theorem singlePart_pos (N : ℕ) : 0<singlePart N := by
  exact prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos

theorem prime_singlePart {p N : ℕ} (hp : p.Prime) :
    p∣singlePart N ↔ N.factorization p=1 := by
  have supp : (singlePart N).primeFactors =
      N.primeFactors.filter (fun q => N.factorization q=1) :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  constructor
  · intro d
    have h := hp.mem_primeFactors d (singlePart_pos N).ne'
    rw [supp] at h
    exact (mem_filter.mp h).2
  intro e
  apply Nat.dvd_of_mem_primeFactors
  rw [supp,mem_filter,←Nat.support_factorization,Finsupp.mem_support_iff,e]
  simp

theorem singlePart_matches {p X Y : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (dv : X∣Y) (hp : p.Prime)
    (hit : p∣singlePart Y) : X.factorization p=1 ∧ Y.factorization p=1 := by
  have one := (prime_singlePart hp).mp hit
  have le := (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr dv p
  have pos := hp.factorization_pos_of_dvd hx.ne'
    (Nat.dvd_of_mem_primeFactors (same.symm.subset
      (hp.mem_primeFactors (Nat.dvd_of_factorization_pos (by omega : Y.factorization p≠0)) hy.ne')))
  exact ⟨by omega,one⟩

theorem singlePart_dvd {X Y : ℕ} (same : X.primeFactors=Y.primeFactors) :
    singlePart Y ∣ X := by
  unfold singlePart
  rw [←same]
  exact (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)

namespace ConcentratedSupport

theorem log_singlePart (N : ℕ) :
    log (singlePart N) = ∑ p∈N.primeFactors, if N.factorization p=1 then log p else 0 := by
  unfold singlePart
  rw [Nat.cast_prod, log_prod (by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero),sum_filter]

theorem log_split_single (N : ℕ) :
    log (rad N) = log (singlePart N) + allRepeated 1 N := by
  rw [log_rad_sum,log_singlePart,allRepeated,←sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  have pos := pr.factorization_pos_of_dvd nz dv
  by_cases one : N.factorization p=1
  · simp [one]
  simp [one,show min (N.factorization p-1) 1=1 by omega]

open private log_budget from Match.HighCost

/-- A prime that occurs only once at the smaller centre needs a
second copy, from the simple part or from the indicated divisor G. -/
theorem log_budget_simple {X Y G : ℕ} (hx : 0<X) (hy : 0<Y) (hg : 0<G)
    (same : X.primeFactors=Y.primeFactors)
    (paid : ∀ p : ℕ, p.Prime → X.factorization p=1 → 2≤Y.factorization p → p∣G) :
    2*log (rad X) ≤ log X + log (singlePart Y) + log G := by
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      2*log p ≤ (X.factorization p:ℝ)*log p +
        (if Y.factorization p=1 then log p else 0) + (G.factorization p:ℝ)*log p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have u := pr.factorization_pos_of_dvd hx.ne' dv
    have v := pr.factorization_pos_of_dvd hy.ne'
      (Nat.dvd_of_mem_primeFactors (same.subset hp))
    have nn := log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p)
    by_cases one : Y.factorization p=1
    · rw [ite_eq_left one]
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤X.factorization p by
        exact_mod_cast u) nn
      linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (G.factorization p)) nn]
    rw [ite_eq_right one,add_zero,←add_mul,←Nat.cast_add]
    have t : 2≤X.factorization p + G.factorization p := by
      by_cases e : X.factorization p=1
      · have := pr.factorization_pos_of_dvd hg.ne' (paid p pr e (by omega))
        omega
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) nn
  have total := sum_le_sum term
  rw [←mul_sum,←log_rad_sum,sum_add_distrib,sum_add_distrib,←log_sum hx,
    same,←log_singlePart] at total
  exact total.trans (add_le_add le_rfl (log_budget hg Y))

theorem quotient_hit {X Y V p : ℕ} (hx : 0<X) (hy : 0<Y) (form : Y=X*V)
    (one : X.factorization p=1) (two : 2≤Y.factorization p) : p∣V := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (form ▸ hy : 0<X*V)
  rw [form,Nat.factorization_mul hx.ne' vp.ne',Finsupp.add_apply,one] at two
  exact Nat.dvd_of_factorization_pos (by omega)

theorem log_gap_simple {x y s : ℕ} (lt : x<y) (lo : 2<s)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors) (dv : x+1∣y+1)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    2*log (rad (x+1)) ≤ log ((x:ℝ)+1) + log (singlePart (y+1)) + log s := by
  obtain ⟨V,form⟩ := dv
  have eq : 2*V+(s-2) = s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<x+1)
    have e : 2*V*(x+1) + (s-2)*(x+1) = s*(x+1)^2*(x+1) := by
      have t : s-2+2=s := by omega
      linarith only [form,gap,Nat.sub_add_cancel lt.le,congrArg (fun a => a*(x+1)) t]
    rwa [mul_comm (x+1),mul_comm (x+1),add_mul]
  have paid (p : ℕ) (_ : p.Prime) (one : (x+1).factorization p=1)
      (two : 2≤(y+1).factorization p) : p∣s-2 := by
    have hit := quotient_hit (by omega) (by omega) form one two
    have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization p≠0)
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hit 2)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow dx (by decide : 2≠0)) _
  have h := log_budget_simple (by omega) (by omega) (by omega) (same 1 (by decide)) paid
  rw [Nat.cast_succ] at h
  exact h.trans (add_le_add le_rfl (log_le_log (by exact_mod_cast (show 0<s-2 by omega)) (by exact_mod_cast Nat.sub_le s 2)))

end ConcentratedSupport
#print axioms singlePart_matches
#print axioms ConcentratedSupport.log_gap_simple
end ErdosWoods.Three
