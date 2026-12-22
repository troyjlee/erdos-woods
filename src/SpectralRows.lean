import SpectralCalibrated
import SpectralGlobal

/-!
# The spectral comparison for each of the six rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Selected ErdosWoods.Comparison.Four.Spectral

/-- All the finite-row transfers used by the four-term bound. -/
theorem rowTransfer : RowTransfer := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  apply (radicals hy.positive j).transfer_by_trials s
  intro _ W hw A F t m K d Z C n p w L H N S f ε V P hd _ T
  exact T.trial_bound W hw hd

theorem benchmarkBound : BenchmarkBound := rowTransfer.benchmark
theorem spectralHeight : SpectralHeight := rowTransfer.height

#print axioms rowTransfer
#print axioms benchmarkBound
#print axioms spectralHeight
end ErdosWoods.Comparison.Orders
