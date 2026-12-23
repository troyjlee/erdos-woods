import Three.Window.Criterion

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

def z : ℕ := 2029420 * 2^111
def R : ℕ := 4118545536400 * 2^222

theorem eq : R = z^2 := by decide +kernel

theorem below : R ≤ Rule.R := by decide +kernel

theorem bounded : Bounded adjusted s.base scale := by
  apply size le_rfl _ ε_upper N_upper
  · exact N_lower
  · exact A_upper

theorem geometry : Geometry s F m R := by
  refine ⟨inputs,bounded,δ_upper,N_upper,by decide +kernel,by decide +kernel,?_⟩
  rw [eq]
  exact pays (W:=7) (V:=Volume.factor 63 D) (by decide)
    (by decide +kernel : 0 < z) Broad.width (by decide +kernel)

theorem estimate : Threshold.Estimate ((2:ℝ)^449089) := by
  exact height (r:=4118545536400) (l:=222) (C:=150) (H:=449089) (j:=215067) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

#print axioms estimate
end Application
end ErdosWoods.Three.Window
