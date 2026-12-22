module

public import Grid.Comparison.ScreenSound
public import Grid.Comparison.ScreenChecks

/-!
# A finite four-term power bound

The range ends at the last start for which the whole block is at most
25729⁴. The proof uses kernel reduction on the least-radical rows.
It does not require an external search-coverage assumption.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four

theorem ratio_screen {y : ℕ} (hy : 0 < y) (hi : y ≤ 25729^4 - 3) :
    19*y ≤ 12*blockRad y :=
  Screen.checked.ratio hy (by unfold Screen.cap; omega)

/-- Every denominator at least 100 works on the same finite range. -/
theorem passes_screen {e y : ℕ} (he : 100 ≤ e) (hy : 0 < y) (hi : y ≤ 25729^4 - 3) :
    PassesAt e y :=
  Screen.checked.passes he hy (by unfold Screen.cap; omega)

/-- The rational margin also covers the stronger exponent 90/89. -/
theorem passes_screen_89 {y : ℕ} (hy : 0 < y) (hi : y ≤ 25729^4 - 3) :
    PassesAt 89 y :=
  Screen.passes_of_rational hy ((Nat.mul_le_mul_left _ hi).trans_lt (by decide +kernel))
    (ratio_screen hy hi)

theorem separates_screen {x y : ℕ} (hx : 0 < x) (hlt : x < y) (hi : y ≤ 25729^4 - 3) :
    ∃ i < 4, ∃ p ∈ (y + i).primeFactors, p ∉ (x + i).primeFactors :=
  Passes.distinguishes (passes_screen (by decide) (hx.trans hlt) hi) hx hlt

/-- This version of finite injectivity also allows the start zero. -/
theorem eq_of_match_screen {k x y : ℕ} (hk : 4 ≤ k)
    (hx : x ≤ 25729^4 - 3) (hy : y ≤ 25729^4 - 3)
    (h : ∀ i < k, (x+i).primeFactors = (y+i).primeFactors) : x = y := by
  have impossible {a b : ℕ} (lt : a < b) (hi : b ≤ 25729^4 - 3)
      (eq : ∀ i < k, (a+i).primeFactors = (b+i).primeFactors) : False := by
    rcases Nat.eq_zero_or_pos a with rfl|pos
    · have := eq_zero_of_match_zero (by omega) eq
      omega
    obtain ⟨i, i4, p, pb, pa⟩ := separates_screen pos lt hi
    exact pa ((eq i (i4.trans_le hk)).symm ▸ pb)
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (impossible lt hy h).elim
  · exact eq
  · exact (impossible gt hx (fun i hi => (h i hi).symm)).elim

end ErdosWoods.Comparison.Four
