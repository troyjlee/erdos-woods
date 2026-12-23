import Three.Arithmetic.Prelift
import Three.Volume.Budget
import Three.Rule.Apply

/-! # Reassembling the length comparison with independent parameters -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open Threshold Bridge Rule
open E.w969710
variable {F : ℝ} {J₀ : ℕ}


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

private theorem positive (hk : k+1 ≤ m) : 1 ≤ m := by omega

theorem assemble (localData : Volume.Inputs (.ofOld s) F m) (hk : Bounded adjusted s k)
    (hu : k ≤ u) (pay : k^5*m ≤ u^6) (budget : (rate u)^12 ≤ D)
    (existsLift : ∀ J : ℝ, J₀ ≤ J → LiftExists 2 (rate u) J) :
    Rule.Arithmetic J₀ D := by
  apply Volume.transfer (T:=table) (start:=start) rfl table_ok.card.2.2 e_pos.le
    quarter localData.nonneg hk.N localData.km
    localData.low localData.high localData.law
  intro J h
  have hm : 1 ≤ m := positive (k:=scale) localData.km
  exact compare (T:=adjusted) (u:=u) (existsLift J h) hk origin hm
    hu pay budget

theorem using_uniform (localData : Volume.Inputs (.ofOld s) F m) (hk : Bounded adjusted s k)
    (hu : k ≤ u) (pay : k^5*m ≤ u^6) :
    Rule.Arithmetic (w257939 2 u) ((rate u)^12) :=
  assemble localData hk hu pay le_rfl fun _ h =>
    uniform_lift (hk.wf.card.2.2.trans_le (hk.k.trans hu)) h

#print axioms using_uniform
end ErdosWoods.Three.Arithmetic
