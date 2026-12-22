module

public import Grid.Comparison.SixBands
import Mathlib.Tactic.Linarith

/-! # Height and stability constants for all four choices of bands -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

theorem band_checks (s : Size) : BandChecks s (Thousand.catalog s) := by
  cases s <;> decide +kernel

theorem gain_nonneg (s : Size) : 0 ≤ gain s :=
  le_trans (by exact_mod_cast (band_checks s).1) (gain_bounds s).1

theorem height_bound (s : Size) :
    ((Thousand.catalog s).height : ℝ) ≤ (factor:ℝ) * (gain s - denominator s) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (gain_bounds s).1 (le_refl (denominator s:ℝ))) factor_pos.le)
  exact_mod_cast (band_checks s).2.1

theorem stability_constant (s : Size) :
    (1:ℝ)/100 + 5*log 2 + 3*log 3/2 + 3*totalMass s < 28*5/6 := by
  have c := (Rat.cast_lt (K := ℝ)).mpr (band_checks s).2.2
  push_cast at c
  have two := (Directed.bounds 2).2
  have three := (Directed.bounds 3).2
  rw [Rat.cast_ofNat] at two three
  linarith only [c,two,three]

#print axioms height_bound
#print axioms stability_constant
end ErdosWoods.Comparison.Four.Spectral
