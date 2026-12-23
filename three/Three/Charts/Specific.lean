import Three.Charts.Forms
import Three.Volume.Coordinates

/-! # Specializing the tests to the three-term graph -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open Arithmetic (adjusted)
open Threshold (e price gamma)

def graph : Test adjusted Rule.capacity where
  r := w932840 e Rule.single
  f := ⟨Rule.factor.ϖ,(1-e)*price,Rule.combined.map (w300223 e)⟩
  single := rfl
  factor := rfl
  card := Volume.coordinate_count
  budget := by
    change 112*(2*w756867 (Rule.combined.map (w300223 e))+11) ≤ Rule.capacity
    rw [w935253, Rule.combined_count]
    unfold Rule.capacity
    ring_nf
    exact le_rfl
  price := by
    change (1-e)*price ≤ 1
    norm_num [e,price]
  cost := by
    change (1-e)*gamma+e ≤ 1
    norm_num [e,gamma]

#print axioms graph
end ErdosWoods.Three.Charts
