import Three.MeanScale.MCriterion
import Three.Refine.NormalInputs

/-! # The reduced cutoff with the residual Gaussian tail bound -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.MeanScale
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Threshold
open Bridge (scale)
open Arithmetic (Bounded adjusted initial)
open Charts (graph)
open Rule (capacity table start)

namespace NormalBound
open Refine.Normal

def z : ℕ := 46341 * 2^237
def R : ℕ := 2147488281 * 2^474

theorem eq : R = z^2 := by decide +kernel

theorem below : R ≤ Rule.R := by decide +kernel

theorem bounded : Bounded adjusted s.base scale := by
  apply Arithmetic.size le_rfl _ ε_upper N_upper
  · rw [Rule.scale_cast]; exact N_lower
  · rw [Rule.scale_cast]; exact A_upper

theorem geometry : Geometry s F m R := by
  refine ⟨inputs,bounded,δ_upper,N_upper,by decide +kernel,by decide +kernel,?_⟩
  rw [eq]
  exact MeanScale.price (W:=15) (V:=Volume.factor 121 D) (by decide)
    (by decide +kernel : 0 < z) Refine.Normal.width (by decide +kernel)

theorem estimate736 : Threshold.Estimate ((2:ℝ)^10657033) := by
  exact height (r:=2147488281) (l:=474) (C:=736) (H:=10657035) (j:=1968801) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem estimate : Threshold.Estimate ((2:ℝ)^7761100) := by
  exact height (r:=2147488281) (l:=474) (C:=536) (H:=7761102) (j:=1433802) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

theorem sharp : Threshold.Estimate ((2:ℝ)^7039287) := by
  exact heightSharp (r:=2147488281) (l:=474) (C:=536) (H:=7039289) (j:=1300875) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

#print axioms sharp
#print axioms estimate
end NormalBound
end ErdosWoods.Three.MeanScale
