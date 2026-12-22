module

public import Grid.Comparison.SixSavings

/-! # Exceptional measured charges in the four calibrations -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

theorem small_checks (s : Size) : SmallChecks s (Thousand.catalog s) := by
  cases s <;> decide +kernel

theorem exceptional_measured (s : Size) {p e : ℕ} (hp : p = 2 ∨ p = 3) (he : 0 < e) :
    (factor:ℝ) * smallCost s p e ≤ (Thousand.catalog s).exceptional p e := by
  have bound : SmallCheck s (Thousand.catalog s) p e := by
    rcases hp with rfl|rfl
    · exact (small_checks s).at_two e he
    exact (small_checks s).at_three e he
  refine (mul_le_mul_of_nonneg_left (small_upper s p e) factor_pos.le).trans ?_
  unfold SmallCheck at bound
  exact_mod_cast bound

#print axioms exceptional_measured
end ErdosWoods.Comparison.Four.Spectral
