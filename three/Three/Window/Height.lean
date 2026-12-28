import Three.Window.Criterion
import Three.Decoupled.Criterion

/-! # The height cutoff after the rounding refund -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Bridge (scale)
open Arithmetic (Bounded)

namespace Application
open Broad

def z : ℕ := 1048576 * 2^94
def R : ℕ := 1099511627776 * 2^188

theorem eq : R = z^2 := by decide +kernel

theorem below : R ≤ Rule.R := by decide +kernel

theorem bounded : Bounded adjusted s.base scale := by
  apply size le_rfl _ ε_upper N_upper
  · exact N_lower
  · exact A_upper

theorem geometry : Geometry s F m R := by
  refine ⟨inputs,bounded,δ_upper,N_upper,by decide +kernel,by decide +kernel,?_⟩
  rw [eq]
  exact pays (W:=7) (V:=Volume.factor 59 D) (by decide)
    (by decide +kernel : 0 < z) Broad.width (by decide +kernel)

theorem single_scale : Threshold.Estimate ((2:ℝ)^251732) := by
  exact height (r:=1099511627776) (l:=188) (C:=100) (H:=251732) (j:=134796) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem estimate : Threshold.Estimate ((9:ℝ)/16 * 2^219898) :=
  ErdosWoods.Three.Decoupled.estimate_dec

#print axioms estimate
end Application
end ErdosWoods.Three.Window
