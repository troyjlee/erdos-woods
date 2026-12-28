import Three.Window.Comparison
import Three.Charts.Specific
import Three.Arithmetic.Adjusted

/-! # Lifting the test graph after the rounding refund -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open Bridge (scale)
open Arithmetic (OriginBound Bounded)
variable {F : ℝ} {J₀ : ℕ}

def adjusted := w405816 e table

def initial (v : adjusted.V) : ℝ := (1-e)*start v-e

theorem quarter : e ≤ 1/4 := by norm_num [e]

theorem origin : OriginBound adjusted initial := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  change 0 ≤ (1-e)*(10626/10000*e)-e ∧ (1-e)*(10626/10000*e)-e ≤ (scale:ℝ)
  unfold e
  constructor <;> linarith only [Rule.scale_big]

theorem size (hs : scale ≤ k) (ha : s.A ≤ k) (he : s.ε ≤ 1)
    (hn : s.N ≤ 1) (inv : 1 ≤ k * s.N) : Bounded adjusted s k :=
  ⟨w995255 table_ok e_pos.le quarter start_ok,coeff_le,hs,ha,he,hn,inv⟩


def graph : Charts.Test adjusted Rule.capacity where
  r := w932840 e single
  f := ⟨factor.ϖ,(1-e)*price,combined.map (w300223 e)⟩
  single := rfl
  factor := rfl
  card := Volume.coordinate_count
  budget := by
    change 82*(2*w756867 (combined.map (w300223 e))+11) ≤ Rule.capacity
    rw [w935253, combined_count]
    exact le_rfl
  price := by
    change (1-e)*price ≤ 1
    norm_num [e,price]
  cost := by
    change (1-e)*gamma+e ≤ 1
    norm_num [e,gamma]

#print axioms graph
end ErdosWoods.Three.Window
