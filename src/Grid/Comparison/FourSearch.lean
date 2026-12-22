module

public import Grid.Comparison.FourCRT

/-!
# Reduction to the finite CRT search

The search tests all primes up to the last prefix prime and the larger
prime factors of `a`. This is a lower bound for the full truncated product
at an arbitrary start. The bound is exact for a prefix chosen by
`exists_prefix`. Hence testing the restricted product introduces neither
false positives nor false negatives when all assignments are considered.

`SearchCovered` isolates the remaining computational assertion. It is a
statement about the outputs of a finite CRT search. This file proves the
mathematical reduction, without asserting that a particular implementation
traversed every pair and assignment.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

def testedPrimes (a p : ℕ) : Finset ℕ :=
  a.primeFactors ∪ (Finset.range (p + 1)).filter Nat.Prime

def testedProduct (g y a p : ℕ) : ℕ :=
  ∏ i ∈ Finset.range 4, ∏ q ∈ testedPrimes a p, q ^ ((y + i).factorization q - (g - 1))

/-- Additional tested primes outside the block contribute one. -/
private theorem extend_block {y i : ℕ} (g a p : ℕ) (hy : 0 < y) (hi : i < 4) :
    (∏ q ∈ (block y).primeFactors, q ^ ((y+i).factorization q - (g-1))) =
      ∏ q ∈ testedPrimes a p ∪ (block y).primeFactors, q ^ ((y+i).factorization q - (g-1)) := by
  apply Finset.prod_subset Finset.subset_union_right
  intro q h hq
  have test := (Finset.mem_union.mp h).resolve_right hq
  have prime : q.Prime := by
    rcases Finset.mem_union.mp test with m | m
    · exact (Nat.mem_primeFactors.mp m).1
    · exact (Finset.mem_filter.mp m).2
  have no : ¬q ∣ y + i := fun d => hq (Nat.mem_primeFactors.mpr
    ⟨prime, d.trans (term_dvd_block y hi), by unfold block; positivity⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd no]

theorem testedProduct_le {y : ℕ} (g a p : ℕ) (hy : 0 < y) :
    testedProduct g y a p ≤ D (g - 1) y := by
  apply Nat.le_of_dvd (show 0 < D (g - 1) y from powers_pos (· - (g - 1)) y)
  unfold testedProduct D
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro i hi
  rw [extend_block g a p hy (Finset.mem_range.mp hi)]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem Prefix.exact_test {g y a p : ℕ} (h : Prefix g y a p) (hy : 0 < y) :
    testedProduct g y a p = D (g - 1) y := by
  unfold testedProduct D
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [extend_block g a p hy (Finset.mem_range.mp hi)]
  apply Finset.prod_subset Finset.subset_union_left
  intro q hq no
  have mem := (Finset.mem_union.mp hq).resolve_left no
  have prime := (Nat.mem_primeFactors.mp mem).1
  have gt : p < q := lt_of_not_ge fun le => no (Finset.mem_union.mpr (Or.inr
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le), prime⟩)))
  have high : ¬ q ^ g ∣ y + i := fun di => no (Finset.mem_union.mpr (Or.inl
    (Nat.mem_primeFactors.mpr ⟨prime, h.filter q prime gt i (Finset.mem_range.mp hi) di,
      (show 0 < a from lt_of_lt_of_le (by decide) h.lower).ne'⟩)))
  have low : (y + i).factorization q < g :=
    lt_of_not_ge fun ge => high ((prime.pow_dvd_iff_le_factorization (by omega)).mpr ge)
  rw [Nat.sub_eq_zero_of_le (by omega : (y+i).factorization q ≤ g - 1), pow_zero]

/-- Pair conditions for one row of the enumeration. The strict lower bound
on the power is equivalent to `a*p` exceeding the integer `g`th root of `L`.
At least two distinct primes are needed for a nonconstant assignment. -/
structure SearchPair (g P L a p : ℕ) : Prop where
  lower : 2 ≤ a
  upper : a ≤ P
  prime : p.Prime
  least : p ≤ a.minFac
  large : L < (a * p) ^ g
  distinct : 2 ≤ (a * p).primeFactors.card

/-- Output condition for a pair and an assignment of offsets. -/
def Hit (g P L a p : ℕ) (s : Assignment (a*p)) : Prop :=
  Varied s ∧
  max L (a ^ g - 3) ≤ residue g s ∧ residue g s ≤ P ^ g - 3 ∧
  residue g s < testedProduct g (residue g s) a p

/-- Characterization of the outputs for one row, before deduplication. -/
theorem hit_iff {g P L y : ℕ} (hg : 3 ≤ g) (hL : 7 ≤ L) :
    (∃ a p, SearchPair g P L a p ∧ ∃ s : Assignment (a*p), Hit g P L a p s ∧ y = residue g s) ↔
      L ≤ y ∧ y ≤ P ^ g - 3 ∧ y < D (g - 1) y := by
  constructor
  · rintro ⟨a, p, _, s, ⟨_, lo, hi, test⟩, rfl⟩
    have low := (le_max_left _ _).trans lo
    exact ⟨low, hi, test.trans_le (testedProduct_le _ _ _ (by omega))⟩
  · rintro ⟨lo, hi, test⟩
    have hy : 7 ≤ y := hL.trans lo
    obtain ⟨a, p, h⟩ := exists_prefix hg hy test
    obtain ⟨s, varied, eq⟩ := h.assignment hg (by omega)
    have upper : a ≤ P := (Nat.pow_le_pow_iff_left (by omega : g ≠ 0)).mp
      (h.previous.trans (by omega))
    have large := h.crossed
    have distinct : 2 ≤ (a * p).primeFactors.card := by
      obtain ⟨q, r, ne⟩ := varied
      exact Finset.one_lt_card.mpr
        ⟨q.val, q.property, r.val, r.property, fun same => ne (congrArg s (Subtype.ext same))⟩
    refine ⟨a, p, ⟨h.lower, upper, h.prime, h.least, by omega, distinct⟩, s, ?_, eq⟩
    unfold Hit
    rw [← eq, h.exact_test (by omega)]
    have := h.previous
    exact ⟨varied, max_le lo (by omega), hi, test⟩

/-- The only missing assertion for a given search interval is that every
successful assignment has been recorded among the certified starts. -/
def SearchCovered (g P L : ℕ) : Prop :=
  ∀ a p, SearchPair g P L a p → ∀ s : Assignment (a * p),
    Hit g P L a p s → residue g s ∈ starts

theorem SearchCovered.contains {g P L y : ℕ} (cover : SearchCovered g P L)
    (hg : 3 ≤ g) (hL : 7 ≤ L) (lo : L ≤ y) (hi : y ≤ P ^ g - 3)
    (test : y < D (g - 1) y) : y ∈ starts := by
  obtain ⟨a, p, pair, s, hit, eq⟩ := (hit_iff hg hL).mpr ⟨lo, hi, test⟩
  exact eq.symm ▸ cover a p pair s hit

theorem firstCoverage_of_search (cover : SearchCovered 3 32000 7) : FirstCoverage :=
  fun _ lo hi test => cover.contains (by decide) le_rfl lo hi test

theorem passes_of_first_search {N y : ℕ} (cover : SearchCovered 3 N 7)
    (hy : 0 < y) (hi : y ≤ N ^ 3 - 3) : PassesAt 26 y := by
  rcases le_or_gt y 6 with small | large
  · exact passes_small_26 hy small
  refine ⟨hy, lt_of_not_ge fun bad => ?_⟩
  have mem := cover.contains (by decide) le_rfl large hi (large_truncation_26 large bad)
  exact bad.not_gt (all_pass_26 y mem).2

theorem passes_first_of_search_811 (cover : SearchCovered 3 32000 7) {y : ℕ}
    (hy : 0 < y) (hi : y ≤ 32000 ^ 3 - 3) : PassesAt 811 y :=
  passes_first_811 (firstCoverage_of_search cover) hy hi

theorem passes_first_of_search (cover : SearchCovered 3 32000 7) {y : ℕ}
    (hy : 0 < y) (hi : y ≤ 32000 ^ 3 - 3) : Passes y :=
  passes_first (firstCoverage_of_search cover) hy hi

end ErdosWoods.Comparison.Four
