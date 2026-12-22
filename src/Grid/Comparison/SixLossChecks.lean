module

public import Grid.Comparison.SixLoss

/-! # All ordinary-prime charges in the four spectral calibrations -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand
open Spectral
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

theorem loss_checks (s : Size) : LossChecks s (catalog s) := by
  cases s <;> decide +kernel

#print axioms loss_checks
end ErdosWoods.Comparison.Four.Thousand
