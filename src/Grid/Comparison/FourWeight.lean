module

public import Grid.Comparison.FourSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From weighted prime estimates to the four-term search

The mathematical reduction follows §§6–8 and §18 of Hexagon 2612.04228v2.
The estimate on the weighted local contributions is a hypothesis. We track
the excess of each exponent separately, including at 2 and 3.
-/

@[expose] public noncomputable section

namespace ErdosWoods.Comparison.Four

open Finset Real

/-- Drop the first t copies of each prime, term by term. -/
def excess (t y i : ℕ) : ℝ :=
  ∑ p ∈ (block y).primeFactors, (((y+i).factorization p - t : ℕ) : ℝ) * log p

private lemma prime_pos {y p : ℕ} (hp : p ∈ (block y).primeFactors) :
    0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos

theorem excess_nonneg (t y i : ℕ) : 0 ≤ excess t y i := by
  refine sum_nonneg fun p hp => mul_nonneg (by positivity) (log_nonneg ?_)
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos

theorem log_blockRad (y : ℕ) :
    log (blockRad y) = ∑ p ∈ (block y).primeFactors, log p := by
  change log (↑(∏ p ∈ (block y).primeFactors, p) : ℝ) = _
  rw [Nat.cast_prod, log_prod (fun _ hp => (prime_pos hp).ne')]

theorem log_truncation (t y : ℕ) :
    log (D t y) = ∑ i ∈ range 4, excess t y i := by
  have pos (i : ℕ) (p : ℕ) (hp : p ∈ (block y).primeFactors) :
      (p:ℝ)^((y+i).factorization p - t) ≠ 0 := pow_ne_zero _ (prime_pos hp).ne'
  simp only [D, Nat.cast_prod, Nat.cast_pow]
  rw [log_prod (fun i _ => prod_ne_zero_iff.mpr (pos i))]
  exact sum_congr rfl fun i _ => by rw [log_prod (pos i)]; simp only [log_pow, excess]

theorem log_term {y i : ℕ} (hy : 0 < y) (hi : i ∈ range 4) :
    log (y+i : ℕ) = ∑ p ∈ (block y).primeFactors, ((y+i).factorization p : ℝ)*log p := by
  have he : y+i = ∏ p ∈ (block y).primeFactors, p ^ (y+i).factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization (by omega : y+i ≠ 0)).trans ?_
    refine prod_subset (Nat.primeFactors_mono (term_dvd_block y (mem_range.mp hi))
      (by unfold block; positivity)) ?_
    intro p hp hnot
    have hd : ¬p ∣ y+i := fun h => hnot
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, by omega⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  conv_lhs => rw [he, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [log_prod (fun _ hp => pow_ne_zero _ (prime_pos hp).ne')]
  simp only [log_pow]

theorem log_clipped {y i : ℕ} (hy : 0 < y) (hi : i ∈ range 4) (t : ℕ) :
    (∑ p ∈ (block y).primeFactors, ((min ((y+i).factorization p) t : ℕ) : ℝ)*log p) =
      log (y+i : ℕ) - excess t y i := by
  rw [log_term hy hi, excess, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro p _
  rw [← sub_mul, ← Nat.cast_sub (Nat.sub_le _ _)]
  congr 2
  omega

end ErdosWoods.Comparison.Four
