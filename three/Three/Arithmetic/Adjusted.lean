import Three.Arithmetic.Readout
import P.M56765
import Three.Volume.Budget
import Three.Rule.Apply

/-! # The adjusted arithmetic rule -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {s : w816080} {k : ℕ}

open Threshold Bridge Rule

def adjusted := w405816 e table

def initial (v : adjusted.V) : ℝ := (1-e)*start v-e

theorem quarter : e ≤ 1/4 := by norm_num [e]

theorem origin : OriginBound adjusted initial := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact w010178 e_pos.le quarter (start_ok r hr).1 (start_ok r hr).2.1

theorem size (hs : scale ≤ k) (ha : s.A ≤ k) (he : s.ε ≤ 1)
    (hn : s.N ≤ 1) (inv : 1 ≤ k * s.N) : Bounded adjusted s k :=
  ⟨w995255 table_ok e_pos.le quarter start_ok,coeff_le,hs,ha,he,hn,inv⟩

end ErdosWoods.Three.Arithmetic
