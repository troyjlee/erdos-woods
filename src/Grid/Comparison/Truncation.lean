module

public import Grid.Comparison.FourData
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The first search interval for four terms

In the notation of sections 2 and 18 of Hexagon 2612.04228v2, the candidate
condition for the first interval is `y < D 2 y`. The exponent is truncated
on each entry separately. We prove the reduction to this condition and the
conclusion for the first interval conditional on `FirstCoverage`.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

set_option exponentiation.threshold 4000

/-- The product of all four entries, before taking a radical. -/
def block (y : ℕ) : ℕ := y * (y + 1) * (y + 2) * (y + 3)

/-- `D (g - 1) y` retains the excess over `g - 1` separately at each
entry. A prime absent from an entry contributes a factor of one. -/
def D (t y : ℕ) : ℕ :=
  ∏ i ∈ Finset.range 4, ∏ p ∈ (block y).primeFactors, p ^ ((y + i).factorization p - t)

/-- A prime shared by two entries divides their distance. Its square cannot
be shared, since the distance is at most three. -/
private theorem pair_limit {p n m : ℕ} (hp : p.Prime) (hn : 0 < n)
    (lt : n < m) (gap : m - n ≤ 3) :
    (n.factorization p = 0 ∨ m.factorization p = 0 ∨ p ≤ m - n) ∧
    (n.factorization p ≤ 1 ∨ m.factorization p ≤ 1) := by
  constructor
  · by_cases h : n.factorization p = 0
    · exact Or.inl h
    by_cases h' : m.factorization p = 0
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.dvd_of_factorization_pos h') (Nat.dvd_of_factorization_pos h))))
  · by_contra! h
    have dn := (hp.pow_dvd_iff_le_factorization hn.ne').mpr h.1
    have dm := (hp.pow_dvd_iff_le_factorization (hn.trans lt).ne').mpr h.2
    have upper : p ^ 2 ≤ m - n := Nat.le_of_dvd (by omega : 0 < m - n) (Nat.dvd_sub dm dn)
    have lower : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega

/-- Two powers per prime suffice, with at most one additional copy of 2 or 3. -/
private theorem exponent_bound {p y : ℕ} (hp : p.Prime) (hy : 0 < y) :
    (block y).factorization p ≤ (if p ≤ 3 then 1 else 0) + 2 +
      ∑ i ∈ Finset.range 4, ((y + i).factorization p - 2) := by
  have a := pair_limit hp hy (by omega : y < y + 1) (by omega)
  have b := pair_limit hp hy (by omega : y < y + 2) (by omega)
  have c := pair_limit hp hy (by omega : y < y + 3) (by omega)
  have d := pair_limit hp (by omega : 0 < y + 1) (by omega : y + 1 < y + 2) (by omega)
  have e := pair_limit hp (by omega : 0 < y + 1) (by omega : y + 1 < y + 3) (by omega)
  have f := pair_limit hp (by omega : 0 < y + 2) (by omega : y + 2 < y + 3) (by omega)
  have := hp.two_le
  unfold block
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero,
    Nat.zero_add]
  split <;> omega

private theorem overhead_le_six (n : ℕ) :
    (∏ p ∈ n.primeFactors, if p ≤ 3 then p else 1) ≤ 6 := by
  have sub : n.primeFactors.filter (· ≤ 3) ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem, h⟩ := Finset.mem_filter.mp hp
    have := (Nat.mem_primeFactors.mp mem).1.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.prod_filter (fun p => p ≤ 3) (fun p => p)]
  apply le_trans (Finset.prod_le_prod_of_subset_of_one_le sub ?_)
  · decide
  · intro p hp _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega

theorem product_le {y : ℕ} (hy : 0 < y) :
    y * (y + 1) * (y + 2) * (y + 3) ≤ 6 * blockRad y ^ 2 * D 2 y := by
  let S := (block y).primeFactors
  have prod : (∏ p ∈ S, p ^ (block y).factorization p) = block y :=
    Nat.prod_factorization_pow_eq_self (by unfold block; positivity)
  calc
    _ = ∏ p ∈ S, p ^ (block y).factorization p := prod.symm
    _ ≤ ∏ p ∈ S, (if p ≤ 3 then p else 1) * p ^ 2 *
        (∏ i ∈ Finset.range 4, p ^ ((y + i).factorization p - 2)) := by
      refine Finset.prod_le_prod fun p hp => ?_
      have prime := (Nat.mem_primeFactors.mp hp).1
      have h := Nat.pow_le_pow_right prime.pos (exponent_bound prime hy)
      rw [Nat.pow_add, Nat.pow_add, ← Finset.prod_pow_eq_pow_sum] at h
      by_cases test : p ≤ 3 <;> simpa [test] using h
    _ = (∏ p ∈ S, if p ≤ 3 then p else 1) * blockRad y ^ 2 * D 2 y := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
        Finset.prod_comm (s := S) (t := Finset.range 4)]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (overhead_le_six _))


/-- At starts at least seven, failure of the radical bound forces the
truncated product to be larger than the start. -/
theorem large_truncation_26 {y : ℕ} (hy : 7 ≤ y) (h : blockRad y ^ 26 ≤ y ^ 27) :
    y < D 2 y := by
  by_contra! hd
  have pos : 0 < y := by omega
  have first : y ^ 4 ≤ 6 * blockRad y ^ 2 * y := by
    calc
      _ = y * y * y * y := by simp [pow_succ]
      _ ≤ block y := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left y (Nat.le_add_right y 1)) (Nat.le_add_right y 2))
        (Nat.le_add_right y 3)
      _ ≤ _ := (product_le pos).trans (Nat.mul_le_mul_left _ hd)
  have seven : 6 ^ 26 < y ^ 24 :=
    lt_of_lt_of_le (by decide +kernel : (6 : ℕ) ^ 26 < 7 ^ 24) (Nat.pow_le_pow_left hy _)
  apply (lt_irrefl (y ^ 104))
  calc
    _ = (y ^ 4) ^ 26 := Nat.pow_mul y 4 26
    _ ≤ (6 * blockRad y ^ 2 * y) ^ 26 := Nat.pow_le_pow_left first _
    _ = 6 ^ 26 * (blockRad y ^ 26) ^ 2 * y ^ 26 := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 6 ^ 26 * (y ^ 27) ^ 2 * y ^ 26 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    _ < y ^ 24 * (y ^ 27) ^ 2 * y ^ 26 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right seven (by positivity)) (by positivity)
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]

theorem large_truncation_811 {y : ℕ} (hy : 7 ≤ y) (h : blockRad y ^ 811 ≤ y ^ 812) :
    y < D 2 y := by
  apply large_truncation_26 hy
  apply le_of_not_gt
  intro bad
  have hs : PassesAt 26 y := ⟨by omega, bad⟩
  exact h.not_gt (hs.mono (by decide : 26 ≤ 811)).2

theorem large_truncation {y : ℕ} (hy : 7 ≤ y) (h : blockRad y ^ 1000 ≤ y ^ 1001) :
    y < D 2 y := by
  apply large_truncation_811 hy
  apply le_of_not_gt
  intro bad
  have hs : PassesAt 811 y := ⟨by omega, bad⟩
  exact h.not_gt (hs.mono (by decide : 811 ≤ 1000)).2

/-- The small cases are independent of the search. -/
theorem passes_small_26 {y : ℕ} (hy : 0 < y) (hi : y ≤ 6) : PassesAt 26 y := by
  have h : ∀ n ≤ 6, 0 < n → n ^ 27 < blockRad n ^ 26 := by decide +kernel
  exact ⟨hy, h y hi hy⟩

theorem passes_small_811 {y : ℕ} (hy : 0 < y) (hi : y ≤ 6) : PassesAt 811 y :=
  (passes_small_26 hy hi).mono (by decide : 26 ≤ 811)

theorem passes_small {y : ℕ} (hy : 0 < y) (hi : y ≤ 6) : Passes y :=
  (passes_small_811 hy hi).mono (by decide : 811 ≤ 1000)

/-- Coverage is the separate assertion needed from the finite enumeration. -/
def FirstCoverage : Prop :=
  ∀ y : ℕ, 7 ≤ y → y ≤ 32000^3 - 3 → y < D 2 y → y ∈ starts

theorem passes_first_811 (cover : FirstCoverage) {y : ℕ} (hy : 0 < y) (hi : y ≤ 32000^3 - 3) :
    PassesAt 811 y := by
  by_cases hsmall : y ≤ 6
  · exact passes_small_811 hy hsmall
  have seven : 7 ≤ y := by omega
  refine ⟨hy, lt_of_not_ge fun h => ?_⟩
  have mem := cover y seven hi (large_truncation_811 seven h)
  exact (radical_bound_811 mem).not_ge h

theorem passes_first (cover : FirstCoverage) {y : ℕ} (hy : 0 < y) (hi : y ≤ 32000^3 - 3) :
    Passes y :=
  (passes_first_811 cover hy hi).mono (by decide : 811 ≤ 1000)

theorem separates_first (cover : FirstCoverage) {x y : ℕ} (hx : 0 < x) (hlt : x < y)
    (hi : y ≤ 32000^3 - 3) :
    ∃ i < 4, ∃ p ∈ (y + i).primeFactors, p ∉ (x + i).primeFactors :=
  (passes_first cover (hx.trans hlt) hi).distinguishes hx hlt

end ErdosWoods.Comparison.Four
