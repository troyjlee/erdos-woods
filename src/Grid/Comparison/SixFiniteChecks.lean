module

public import Grid.Comparison.SixFinite

/-! # Certified finite quadratic fees for all columns -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def ceiling (s : Size) : ℚ :=
  (match s with
  | .n8 => 1564670720243
  | .n16 => 1593748695326
  | .n32 => 1660958094591
  | .n50 => 1728372926797) / (factor:ℚ)

theorem checks (s : Size) : totalHi s ≤ ceiling s := by
  cases s <;> decide +kernel

theorem certified (s : Size) : total s ≤ (ceiling s:ℝ) :=
  (total_upper s).trans ((Rat.cast_le (K:=ℝ)).mpr (checks s))

#print axioms certified
end ErdosWoods.Comparison.Four.Spectral.Finite
