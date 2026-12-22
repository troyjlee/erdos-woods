module

public import Grid.Comparison.SixInfinity

/-! # Certified archimedean quadratic fees for all columns -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral.Infinity
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def ceiling (s : Size) : ℚ :=
  (match s with
  | .n8 => -487607896474
  | .n16 => -386401736917
  | .n32 => -314524965125
  | .n50 => -286870828880) / (factor:ℚ)

theorem checks (s : Size) : totalHi s ≤ ceiling s := by
  cases s <;> decide +kernel

theorem certified (s : Size) : total s ≤ (ceiling s:ℝ) :=
  (total_upper s).trans ((Rat.cast_le (K:=ℝ)).mpr (checks s))

#print axioms certified
end ErdosWoods.Comparison.Four.Spectral.Infinity
