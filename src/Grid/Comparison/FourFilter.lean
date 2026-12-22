module

public import Grid.Comparison.FourSearch

/-!
# Reducing the valuation test to one site per prime

The search can locate a possible entry using only a power of the prime
that fits in an unsigned word. This file models the guarded multiplication
and the offset calculation in natural numbers. It proves equality with the
full valuation product, without assuming a machine implementation correct.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

/-- Starting at one, multiply by `q` while the next power fits under `W`.
Once the guard fails it keeps failing, so the value remains unchanged. -/
def wordPower (W q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let f := wordPower W q k
    if f ≤ W / q then f * q else f

/-- The multiplication is bounded by `W`, and the result divides the
full prime power even when the loop stops early. -/
theorem wordPower_spec {W q : ℕ} (hw : 0 < W) (hq : 0 < q) (g : ℕ) :
    wordPower W q g ≤ W ∧ wordPower W q g ∣ q ^ g ∧
      (wordPower W q g = q ^ g ∨ W / q < wordPower W q g) := by
  induction g with
  | zero => exact ⟨hw, one_dvd _, Or.inl (pow_zero _).symm⟩
  | succ g ih =>
    obtain ⟨le, dvd, stop⟩ := ih
    simp only [wordPower, pow_succ]
    split
    · next h =>
      have eq := stop.resolve_right (not_lt_of_ge h)
      exact ⟨(Nat.le_div_iff_mul_le hq).mp h, Nat.mul_dvd_mul dvd dvd_rfl,
        Or.inl (congrArg (· * q) eq)⟩
    · next h => exact ⟨le, dvd.trans (Nat.dvd_mul_right _ _), Or.inr (lt_of_not_ge h)⟩

theorem wordPower_large {g q W : ℕ} (hg : 3 ≤ g) (hq : q.Prime) (hw : q ^ 2 ≤ W) :
    4 ≤ wordPower W q g := by
  have mono : Monotone (wordPower W q) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [wordPower]
    split
    · exact Nat.le_mul_of_pos_right _ hq.pos
    · exact le_rfl
  have h₁ : q ≤ W / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [← pow_two])
  have h₂ : 1 ≤ W / q := hq.one_lt.le.trans h₁
  have eq : wordPower W q 2 = q ^ 2 := by
    simp [wordPower, h₂, h₁, pow_two]
  exact le_trans ((Nat.pow_le_pow_left hq.two_le 2).trans_eq eq.symm)
    (mono (by omega : 2 ≤ g))

/-- Offset of the first multiple of `f` at or above `y`. -/
def site (f y : ℕ) : ℕ := if y % f = 0 then 0 else f - y % f

theorem site_eq {f y i : ℕ} (hf : 4 ≤ f) (hi : i < 4) (hd : f ∣ y + i) :
    site f y = i := by
  have d : f ∣ y % f + i := by
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero]
  have lr := Nat.mod_lt y (by omega : 0 < f)
  obtain ⟨k, hk⟩ := d
  have small : k ≤ 1 := by
    by_contra! big
    have := Nat.mul_le_mul_left f big
    omega
  unfold site
  rcases Nat.eq_zero_or_pos k with zero | pos
  · rw [zero, mul_zero] at hk
    split <;> omega
  · rw [show k = 1 by omega, mul_one] at hk
    split <;> omega

/-- After locating the only possible site, use its actual valuation. -/
def contribution (W g y q : ℕ) : ℕ :=
  let i := site (wordPower W q g) y
  if i < 4 then q ^ ((y + i).factorization q - (g - 1)) else 1

theorem contribution_eq {g q W : ℕ} (y : ℕ) (hg : 3 ≤ g) (hq : q.Prime)
    (hw : q ^ 2 ≤ W) :
    contribution W g y q =
      ∏ i ∈ Finset.range 4, q ^ ((y+i).factorization q - (g-1)) := by
  let j := site (wordPower W q g) y
  have large := wordPower_large hg hq hw
  have dv := (wordPower_spec ((pow_pos hq.pos 2).trans_le hw) hq.pos g).2.1
  have away (i : ℕ) (hi : i ∈ Finset.range 4) (hne : i ≠ j) :
      q ^ ((y+i).factorization q - (g-1)) = 1 := by
    by_cases hz : y+i = 0
    · simp [hz]
    have low : (y+i).factorization q < g := by
      apply lt_of_not_ge
      intro ge
      have di := dv.trans ((hq.pow_dvd_iff_le_factorization hz).mpr ge)
      exact hne (site_eq large (Finset.mem_range.mp hi) di).symm
    rw [Nat.sub_eq_zero_of_le (by omega : (y+i).factorization q ≤ g-1), pow_zero]
  change (if j < 4 then q ^ ((y+j).factorization q - (g-1)) else 1) = _
  split
  · next hi => exact (Finset.prod_eq_single_of_mem j (Finset.mem_range.mpr hi) away).symm
  · next hi =>
    exact (Finset.prod_eq_one fun i h => away i h
      (fun he => hi (he ▸ Finset.mem_range.mp h))).symm

def wordProduct (W g y a p : ℕ) : ℕ :=
  ∏ q ∈ testedPrimes a p, contribution W g y q

theorem SearchPair.wordProduct_eq {W g P L a p : ℕ} (h : SearchPair g P L a p)
    (hg : 3 ≤ g) (hw : P^2 ≤ W) (y : ℕ) :
    wordProduct W g y a p = testedProduct g y a p := by
  have ha : 0 < a := lt_of_lt_of_le (by decide) h.lower
  have bound := (h.least.trans (Nat.minFac_le ha)).trans h.upper
  unfold wordProduct testedProduct
  rw [Finset.prod_comm (s := Finset.range 4)]
  refine Finset.prod_congr rfl ?_
  intro q hq
  have prime_le : q.Prime ∧ q ≤ P := by
    rcases Finset.mem_union.mp hq with m | m
    · obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp m
      exact ⟨prime, (Nat.le_of_dvd ha dvd).trans h.upper⟩
    · obtain ⟨mem, prime⟩ := Finset.mem_filter.mp m
      exact ⟨prime, (Nat.le_of_lt_succ (Finset.mem_range.mp mem)).trans bound⟩
  exact contribution_eq y hg prime_le.1 ((Nat.pow_le_pow_left prime_le.2 2).trans hw)

/-- Finite description of the accepted prefix pairs for this row. -/
def pairs (g P L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 P ×ˢ Finset.Icc 2 P).filter fun z =>
    z.2.Prime ∧ z.2 ≤ z.1.minFac ∧ L < (z.1*z.2)^g ∧ 2 ≤ (z.1*z.2).primeFactors.card

theorem mem_pairs {g P L a p : ℕ} :
    (a, p) ∈ pairs g P L ↔ SearchPair g P L a p := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨lo, hi⟩, _⟩, pr, le, large, distinct⟩
    exact ⟨lo, hi, pr, le, large, distinct⟩
  · intro h
    have ha : 0 < a := lt_of_lt_of_le (by decide) h.lower
    have hp := (h.least.trans (Nat.minFac_le ha)).trans h.upper
    exact ⟨⟨⟨h.lower, h.upper⟩, h.prime.two_le, hp⟩, h.prime, h.least, h.large, h.distinct⟩

/-- Successful assignments using the single-site calculation. -/
def wordHits (W g P L a p : ℕ) : Finset (Assignment (a*p)) :=
  Finset.univ.filter fun s =>
    (∃ q r, s q ≠ s r) ∧ max L (a^g - 3) ≤ residue g s ∧ residue g s ≤ P^g - 3 ∧
    residue g s < wordProduct W g (residue g s) a p

theorem SearchPair.mem_wordHits {W g P L a p : ℕ} (h : SearchPair g P L a p)
    (hg : 3 ≤ g) (hw : P^2 ≤ W) (s : Assignment (a*p)) :
    s ∈ wordHits W g P L a p ↔ Hit g P L a p s := by
  simp only [wordHits, Finset.mem_filter, Finset.mem_univ, true_and, Hit, Varied,
    h.wordProduct_eq hg hw]

/-- Distinct outputs of the mathematical search with unsigned word limit `W`. -/
def rowStarts (W g P L : ℕ) : Finset ℕ :=
  (pairs g P L).biUnion fun z => (wordHits W g P L z.1 z.2).image (residue g)

theorem mem_rowStarts {W g P L y : ℕ} (hg : 3 ≤ g) (hw : P^2 ≤ W) :
    y ∈ rowStarts W g P L ↔
      ∃ a p, SearchPair g P L a p ∧ ∃ s : Assignment (a*p), Hit g P L a p s ∧ y = residue g s := by
  constructor
  · intro h
    obtain ⟨⟨a, p⟩, mem, hy⟩ := Finset.mem_biUnion.mp h
    have pair := mem_pairs.mp mem
    obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp hy
    exact ⟨a, p, pair, s, (pair.mem_wordHits hg hw s).mp hs, eq.symm⟩
  · rintro ⟨a, p, pair, s, hit, eq⟩
    exact Finset.mem_biUnion.mpr ⟨(a, p), mem_pairs.mpr pair,
      Finset.mem_image.mpr ⟨s, (pair.mem_wordHits hg hw s).mpr hit, eq.symm⟩⟩

theorem mem_rowStarts_iff {W g P L y : ℕ} (hg : 3 ≤ g) (hw : P^2 ≤ W) (hL : 7 ≤ L) :
    y ∈ rowStarts W g P L ↔ L ≤ y ∧ y ≤ P^g - 3 ∧ y < D (g - 1) y :=
  (mem_rowStarts hg hw).trans (hit_iff hg hL)

/-- Completeness for one row amounts to a finite set inclusion. -/
theorem searchCovered_iff_subset {W g P L : ℕ} (hg : 3 ≤ g) (hw : P^2 ≤ W) :
    SearchCovered g P L ↔ rowStarts W g P L ⊆ starts.toFinset := by
  constructor
  · intro cover y hy
    obtain ⟨a, p, pair, s, hit, eq⟩ := (mem_rowStarts hg hw).mp hy
    exact List.mem_toFinset.mpr (eq.symm ▸ cover a p pair s hit)
  · intro h a p pair s hit
    exact List.mem_toFinset.mp (h ((mem_rowStarts hg hw).mpr ⟨a, p, pair, s, hit, rfl⟩))

theorem passes_first_of_subset_811 {W : ℕ} (hw : 32000^2 ≤ W)
    (checked : rowStarts W 3 32000 7 ⊆ starts.toFinset) {y : ℕ}
    (hy : 0 < y) (hi : y ≤ 32000^3 - 3) : PassesAt 811 y :=
  passes_first_of_search_811 ((searchCovered_iff_subset (by decide) hw).mpr checked) hy hi

end ErdosWoods.Comparison.Four
