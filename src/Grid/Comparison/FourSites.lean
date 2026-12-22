module

public import Grid.Comparison.FourHeight

/-!
# Local patterns for four consecutive integers

The two even terms have valuations 1 and at least 2. At 3 we choose
the larger valuation when both endpoints are multiples, breaking a tie
at the first term. For a prime above 3 there is only one possible site.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four
open Finset

/-- The second site for 2 is two positions away. For 3 it can only be
the opposite endpoint. The index four denotes no second site. -/
def otherSite (p i : ℕ) : ℕ :=
  if p = 2 then (i+2)%4 else if i = 0 ∨ i = 3 then 3-i else 4

def pattern (p i e j : ℕ) : ℕ :=
  if i = j then e else if j = otherSite p i then 1 else 0

def Allowed (p i e : ℕ) : Prop :=
  i < 4 ∧ (if p = 2 then 2 ≤ e else 1 ≤ e ∧ (i = 3 → 2 ≤ e))

def AtSite (y p i e : ℕ) : Prop :=
  Allowed p i e ∧ ∀ j < 4, (y+j).factorization p = pattern p i e j

private theorem double {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : p^2 ∣ n) :
    2 ≤ n.factorization p :=
  (hp.pow_dvd_iff_le_factorization hn.ne').mp h

private theorem single {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (h : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have h1 := hp.factorization_pos_of_dvd hn.ne' h
  have h2 := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr hs
  omega

theorem at_two {y : ℕ} (hy : 0 < y) : ∃ i e, AtSite y 2 i e := by
  have main : ∃ i < 4, 4 ∣ y+i := by
    use (4-y%4)%4
    omega
  obtain ⟨i, hi, h⟩ := main
  refine ⟨i, (y+i).factorization 2,
    ⟨hi, by simpa using double Nat.prime_two (by omega : 0 < y+i) (by simpa using h)⟩, ?_⟩
  intro j hj
  by_cases hj' : i = j
  · subst j
    simp [pattern]
  simp only [pattern, hj', ↓reduceIte]
  split
  · rename_i he
    simp [otherSite] at he
    exact single Nat.prime_two (by omega) (by omega) (by norm_num; omega)
  · rename_i he
    simp [otherSite] at he
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem at_three {y : ℕ} (hy : 0 < y) : ∃ i e, AtSite y 3 i e := by
  have main : ∃ i < 4, 3 ∣ y+i ∧ (i = 3 ↔ 9 ∣ y+3) := by
    by_cases h : 9 ∣ y+3
    · exact ⟨3, by omega⟩
    exact ⟨(3-y%3)%3, by omega⟩
  obtain ⟨i, hi, h, hi3⟩ := main
  refine ⟨i, (y+i).factorization 3, ⟨hi, ?_⟩, ?_⟩
  · simp only [show (3:ℕ) ≠ 2 by decide, ↓reduceIte]
    refine ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) h, ?_⟩
    intro he
    exact double Nat.prime_three (by omega) (by norm_num; omega)
  intro j hj
  by_cases hj' : i = j
  · subst j
    simp [pattern]
  simp only [pattern, hj', ↓reduceIte]
  split
  · rename_i he
    simp [otherSite] at he
    split at he
    · exact single Nat.prime_three (by omega) (by omega) (by norm_num; omega)
    · omega
  · rename_i he
    simp [otherSite] at he
    apply Nat.factorization_eq_zero_of_not_dvd
    split at he <;> omega

theorem small_mem {y p i e : ℕ} (hy : 0 < y) (hp : p.Prime) (h : AtSite y p i e) :
    p ∈ (block y).primeFactors := by
  have hd : p ∣ y+i := by
    by_contra bad
    have hx := h.2 i h.1.1
    simp [Nat.factorization_eq_zero_of_not_dvd bad, pattern] at hx
    have := h.1.2
    split at this <;> omega
  exact Nat.mem_primeFactors.mpr ⟨hp, hd.trans (term_dvd_block y h.1.1),
    by unfold block; positivity⟩

theorem unique_large {p y : ℕ} (hp : p ∈ (block y).primeFactors) (hl : 5 ≤ p) :
    ∃ i < 4, p ∣ y+i ∧ ∀ j < 4, j ≠ i → (y+j).factorization p = 0 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hu : ∃ i < 4, p ∣ y+i := by
    simp only [block, pr.dvd_mul] at hd
    rcases hd with ((h|h)|h)|h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
  obtain ⟨i, hi, hx⟩ := hu
  refine ⟨i, hi, hx, fun j hj hji => Nat.factorization_eq_zero_of_not_dvd ?_⟩
  intro hy
  rcases lt_or_gt_of_ne hji with lt | gt
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hx hy)
    omega
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hy hx)
    omega

end ErdosWoods.Comparison.Four
