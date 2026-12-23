import Three.MeanScale.MCriterion
import Three.Refine.WideInputs

/-! # The reduced cutoff with separate interpolation along each axis -/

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

namespace PerAxis
open Refine.Wide

def z : ℕ := 117957 * 2^265
def R : ℕ := 13913853849 * 2^530

theorem eq : R = z^2 := by decide +kernel

theorem below : R ≤ Rule.R := by decide +kernel

theorem bounded : Bounded adjusted s.base scale := by
  apply Arithmetic.size le_rfl _ ε_upper N_upper
  · rw [Rule.scale_cast]; exact N_lower
  · rw [Rule.scale_cast]; exact A_upper

theorem geometry : Geometry s F m R := by
  refine ⟨inputs,bounded,δ_upper,N_upper,by decide +kernel,by decide +kernel,?_⟩
  rw [eq]
  exact MeanScale.price (W:=54) (V:=Volume.factor 502 D) (by decide)
    (by decide +kernel : 0 < z) Refine.Wide.width (by decide +kernel)

theorem estimate : Threshold.Estimate ((2:ℝ)^11895436) := by
  exact height (r:=13913853849) (l:=530) (C:=736) (H:=11895438) (j:=2139434) geometry below
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) rfl (by decide)

#print axioms estimate
end PerAxis
end ErdosWoods.Three.MeanScale
