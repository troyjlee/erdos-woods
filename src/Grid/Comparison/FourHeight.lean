module

public import Grid.Comparison.FourWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The four-term reduction from weighted height estimates

An estimate at a fixed truncation level implies a radical bound unless the
truncated product exceeds the start. Such starts were isolated by the CRT
search. The spectral input and the coverage of that search are explicit
hypotheses. See §§6–8 and §18 of Hexagon 2612.04228v2.
-/

@[expose] public noncomputable section

namespace ErdosWoods.Comparison.Four
open Finset Real

set_option exponentiation.threshold 1000

/-- The height, prime budget, additive error and endpoint and inner weights
are in the same units. All may be scaled by a common positive factor. -/
structure Profile where
  height : ℕ
  rate : ℕ
  fee : ℕ
  outer : ℕ
  inner : ℕ

namespace Profile
variable (P : Profile)

/-- Truncate the four exponents separately and weight the two ends equally. -/
def weight (i : ℕ) : ℝ := if i = 0 ∨ i = 3 then P.outer else P.inner
def peak : ℝ := max (P.outer : ℝ) P.inner
/-- The log slope multiplied by k for the target exponent (k+1)/k. -/
def slope (k : ℕ) : ℝ :=
  k * ((P.height : ℝ) + (∑ i ∈ range 4, P.weight i) - P.peak) - (k+1 : ℝ)*P.rate

def Good (k L : ℕ) : Prop := 0 < P.slope k ∧ k * (P.fee : ℝ) < P.slope k * log L

/-- Each prime has a charge after the fixed small-prime costs have been paid.
This is the input required from the analytic part of the argument. -/
def Estimate (t y : ℕ) : Prop :=
  ∃ charge : ℕ → ℝ,
    P.height * log y ≤ (P.fee : ℝ) + ∑ p ∈ (block y).primeFactors, charge p * log p ∧
    ∀ p ∈ (block y).primeFactors, charge p +
      ∑ i ∈ range 4, P.weight i * (min ((y+i).factorization p) t : ℕ) ≤ P.rate

variable {P} {t y L k : ℕ}

theorem Estimate.sum (h : P.Estimate t y) (hy : 0 < y) :
    P.height * log y + ∑ i ∈ range 4, P.weight i * (log (y+i : ℕ) - excess t y i)
      ≤ (P.fee : ℝ) + P.rate * log (blockRad y) := by
  obtain ⟨charge, bound, localLe⟩ := h
  have hsum := Finset.sum_le_sum (s := (block y).primeFactors)
    (fun p hp => mul_le_mul_of_nonneg_right (localLe p hp)
      (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos :
        (1:ℝ) ≤ p)))
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm (s := (block y).primeFactors) (t := range 4)] at hsum
  have terms :
      (∑ i ∈ range 4, ∑ p ∈ (block y).primeFactors,
        P.weight i * (↑(min ((y+i).factorization p) t) * log p)) =
      ∑ i ∈ range 4, P.weight i * (log (y+i : ℕ) - excess t y i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, log_clipped hy hi]
  rw [terms, ← mul_sum, ← log_blockRad] at hsum
  linarith only [bound, hsum]

theorem Estimate.global (h : P.Estimate t y) (hy : 0 < y) :
    ((P.height:ℝ) + ∑ i ∈ range 4, P.weight i) * log y ≤
      (P.fee:ℝ) + P.rate * log (blockRad y) + P.peak * log (D t y) := by
  have hab (i : ℕ) (_ : i ∈ range 4) :
      P.weight i * log y - P.peak * excess t y i ≤
      P.weight i * (log (y+i : ℕ) - excess t y i) := by
    have hm : log y ≤ log (y+i : ℕ) :=
      log_le_log (by exact_mod_cast hy) (by exact_mod_cast Nat.le_add_right y i)
    have h0 : 0 ≤ P.weight i := by unfold weight; split <;> positivity
    have hp : P.weight i ≤ P.peak := by
      unfold peak weight
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hm h0)
      (mul_le_mul_of_nonneg_right hp (excess_nonneg t y i))
  have hs := Finset.sum_le_sum hab
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← log_truncation] at hs
  rw [add_mul]
  linarith only [h.sum hy, hs]

theorem Estimate.passes (h : P.Estimate t y) (hL : 0 < L)
    (good : P.Good k L) (lo : L ≤ y) (small : D t y ≤ y ∨ P.peak = 0) :
    PassesAt k y := by
  have hy := hL.trans_le lo
  refine ⟨hy, ?_⟩
  by_contra! bad
  have hr : 0 < blockRad y := pos_rad _
  have logs := log_le_log (by positivity : (0:ℝ) < (blockRad y:ℝ)^k)
    (by exact_mod_cast bad : (blockRad y:ℝ)^k ≤ (y:ℝ)^(k+1))
  rw [log_pow, log_pow] at logs
  push_cast at logs
  have rate := mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg (α := ℝ) P.rate)
  have ex : P.peak * log (D t y) ≤ P.peak * log y := by
    rcases small with hD | ho
    · have hd : 0 < D t y := by
        unfold D
        refine prod_pos fun i _ => prod_pos fun p hp => ?_
        exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by exact_mod_cast hd) (by exact_mod_cast hD))
        ((Nat.cast_nonneg _).trans (le_max_left _ _))
    rw [ho, zero_mul, zero_mul]
  have hs := good.2.trans_le (mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast hL) (Nat.cast_le.mpr lo)) good.1.le)
  unfold slope at hs
  have total := mul_le_mul_of_nonneg_left
    ((h.global hy).trans (add_le_add_right ex _)) (Nat.cast_nonneg (α := ℝ) k)
  linarith only [hs, total, rate]

theorem passes_of_search {g N : ℕ} (hk : 26 ≤ k) (hg : 3 ≤ g) (hL : 7 ≤ L) (lo : L ≤ y)
    (hi : y ≤ N^g - 3) (good : P.Good k L) (h : P.Estimate (g-1) y)
    (cover : SearchCovered g N L) : PassesAt k y := by
  rcases le_or_gt (D (g-1) y) y with small | big
  · exact h.passes (by omega) good lo (.inl small)
  · exact (all_pass_26 _ (cover.contains hg hL lo hi big)).mono hk

end Profile
end ErdosWoods.Comparison.Four
