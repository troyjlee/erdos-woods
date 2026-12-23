module

public import Grid.Comparison.CRTSearch
public import Grid.Comparison.ScreenBound

/-! # The stronger estimate with the same six spectral inputs -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand
open Spectral
set_option exponentiation.threshold 1024

theorem percent (h : SixInput catalog) {y : ℕ} (hy : 0 < y) : PassesAt 100 y := by
  rcases le_or_gt y (25729^4-3) with hi|lo
  · exact passes_screen (by decide) hy hi
  exact late h search (by unfold start; omega : start ≤ y)

theorem power (h : SixInput catalog) {y : ℕ} (hy : 0 < y) :
    y^1001 < blockRad y^1000 :=
  ((percent h hy).mono (by decide : 100 ≤ 1000)).2

#print axioms percent
end ErdosWoods.Comparison.Four.Thousand
