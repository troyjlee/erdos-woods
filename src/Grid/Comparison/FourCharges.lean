module

public import Grid.Comparison.FourSites
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite tests on local contributions

For the small primes, the larger valuation belongs to one of six bins.
The index of the other term is supplied by the pattern theorem. For a prime
above three, one pair of prices per clipped exponent covers the endpoints
and inner terms. All these comparisons use only natural numbers.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four

open Finset Real

def Profile.coeff (P : Profile) (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 3 then P.outer else P.inner

@[simp] theorem Profile.coeff_cast (P : Profile) (i : ℕ) :
    (P.coeff i : ℝ) = P.weight i := by simp [coeff, weight]

/-- Weighted charges after multiplying every coefficient by the same scale.
The small-prime tables are ordered by bin, then distinguished position. -/
structure Charges where
  base : ℕ
  extra2 : ℕ
  extra3 : ℕ
  two : List ℕ
  three : List ℕ
  other : List (ℕ × ℕ)

namespace Charges

def bin (p e : ℕ) : ℕ :=
  if p = 2 then
    if e < 3 then 0 else if e < 4 then 1 else if e < 12 then 2
    else if e < 24 then 3 else if e < 60 then 4 else 5
  else
    if e < 2 then 0 else if e < 3 then 1 else if e < 12 then 2
    else if e < 24 then 3 else if e < 36 then 4 else 5

/-- The last bin only needs the truncation depth. -/
def cap (p t b : ℕ) : ℕ :=
  if b = 0 then (if p = 2 then 2 else 1)
  else if b = 1 then (if p = 2 then 3 else 2)
  else if b = 2 then 11 else if b = 3 then 23
  else if b = 4 then (if p = 2 then 59 else 35) else t

private theorem bin_ok {p i e : ℕ} (t : ℕ) (h : Allowed p i e) :
    bin p e < 6 ∧ ¬(p = 3 ∧ i = 3 ∧ bin p e = 0) ∧
      min e t ≤ min (cap p t (bin p e)) t := by
  unfold bin
  have H := h.2
  split_ifs <;> norm_num [cap] <;> split_ifs at * <;> omega

variable (C : Charges)

def extra (p : ℕ) := if p = 2 then C.extra2 else C.extra3

def small (p i b : ℕ) : ℕ :=
  (if p = 2 then C.two else C.three).getD (4*b+i) 0

def large (i e : ℕ) : ℕ :=
  if e = 0 then 0 else
    let costs := C.other.getD (e-1) (0,0)
    if i = 0 ∨ i = 3 then costs.1 else costs.2

def clipped (P : Profile) (t p i e j : ℕ) :=
  P.coeff j * min (pattern p i e j) t

def small_ok (P : Profile) (t p : ℕ) : Prop :=
  ∀ b ∈ List.range 6, ∀ i ∈ List.range 4, ¬(p = 3 ∧ i = 3 ∧ b = 0) →
    let f := clipped P t p i (cap p t b)
    C.small p i b + (f 0 + f 1 + f 2 + f 3) ≤ C.extra p + P.rate

instance (P : Profile) (t p : ℕ) : Decidable (C.small_ok P t p) := by
  unfold small_ok
  infer_instance

def large_ok (P : Profile) (t : ℕ) : Prop :=
  ∀ e ∈ List.range (t+1), ∀ i ∈ List.range 4,
    C.large i e + P.coeff i * e ≤ P.rate

instance (P : Profile) (t : ℕ) : Decidable (C.large_ok P t) := by
  unfold large_ok
  infer_instance

def Accepted (P : Profile) (t : ℕ) : Prop :=
  C.base * 10000000000 + C.extra2 * 6931471808 + C.extra3 * 10986122888 ≤
    P.fee * 10000000000 ∧
  C.small_ok P t 2 ∧ C.small_ok P t 3 ∧ C.large_ok P t

instance (P : Profile) (t : ℕ) : Decidable (C.Accepted P t) := by
  unfold Accepted
  infer_instance

variable {C} {P : Profile} {t y p i e : ℕ}

theorem Accepted.fees (h : C.Accepted P t) :
    (C.base : ℝ) + C.extra2 * log 2 + C.extra3 * log 3 ≤ P.fee := by
  have bound : (C.base : ℝ) * 10000000000 + C.extra2 * 6931471808 +
      C.extra3 * 10986122888 ≤ (P.fee : ℝ) * 10000000000 := by exact_mod_cast h.1
  linarith only [bound, mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) C.extra2),
    mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α := ℝ) C.extra3)]

def weightSum (P : Profile) (t y p : ℕ) : ℝ :=
  ∑ j ∈ range 4, P.weight j * (min ((y+j).factorization p) t : ℕ)

theorem small_ok.bound (ok : C.small_ok P t p) (h : AtSite y p i e) :
    (C.small p i (bin p e) : ℝ) - C.extra p + weightSum P t y p ≤ P.rate := by
  obtain ⟨idx, skip, le⟩ := bin_ok t h.1
  have captest := ok (bin p e) (List.mem_range.mpr idx) i
    (List.mem_range.mpr h.1.1) skip
  have capsum : C.small p i (bin p e) +
      ∑ j ∈ range 4, clipped P t p i (cap p t (bin p e)) j ≤ C.extra p + P.rate := by
    simpa [sum_range_succ] using captest
  have total : C.small p i (bin p e) +
      ∑ j ∈ range 4, P.coeff j * min ((y+j).factorization p) t ≤ C.extra p + P.rate := by
    refine le_trans (Nat.add_le_add_left (sum_le_sum fun j hj => ?_) _) capsum
    rw [h.2 j (mem_range.mp hj), clipped]
    apply Nat.mul_le_mul_left
    unfold pattern
    split <;> first | exact le | exact le_rfl
  have hr := Nat.cast_le (α := ℝ) |>.mpr total
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Profile.coeff_cast] at hr
  unfold weightSum
  linarith only [hr]

def largeSum (C : Charges) (t y p : ℕ) : ℝ :=
  ∑ j ∈ range 4, (C.large j (min ((y+j).factorization p) t) : ℝ)

theorem large_ok.bound (ok : C.large_ok P t) (hp : p ∈ (block y).primeFactors)
    (hl : 5 ≤ p) : C.largeSum t y p + weightSum P t y p ≤ P.rate := by
  obtain ⟨i, hi, _, unique⟩ := unique_large hp hl
  rw [largeSum, weightSum, ← sum_add_distrib]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have he : min ((y+i).factorization p) t < t + 1 := by omega
    have a := ok _ (List.mem_range.mpr he) i (List.mem_range.mpr hi)
    have h := (Nat.cast_le (α := ℝ)).mpr a
    simpa only [Nat.cast_add, Nat.cast_mul, Profile.coeff_cast] using h
  · intro j hj ne
    simp [unique j (mem_range.mp hj) ne, large]

end Charges
end ErdosWoods.Comparison.Four
