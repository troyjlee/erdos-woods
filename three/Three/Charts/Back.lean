import Three.Arithmetic.Frames
import Three.Charts.Contact
import Three.Charts.Specific
import Three.Volume.Paper

/-! # The local part of the fixed-parameter comparison -/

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


theorem Test.comparison (a : Test T w) (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : Arithmetic.OriginBound T a₀) (he : 0 ≤ ε) (hj : 0 < J)
    (pay : 13*w*ε/s.base.N + 6*(w*ε) ≤ 1/m)
    (data : Arithmetic.Frames T s.base k w m D J ε (a.list s a₀)) :
    Volume.Comparison T a₀ s m D J := by
  intro M nz sz
  obtain ⟨q,hq,avoid,qsize,produce⟩ := data M nz sz
  refine ⟨q,hq,avoid,qsize,?_⟩
  intro y e adm
  obtain ⟨L,p,hp,hp',W,ζ,σ,X,cop,exactness,uniform,low,high,fits⟩ := produce y e adm
  refine ⟨p,hp,hp',W,ζ,σ,X,cop,exactness,uniform,low,high,?_⟩
  intro y' lift
  exact a.transfer h hd ho he hj adm lift L (fits y' lift) pay

open Volume.Paper
open Bridge (scale)
open Arithmetic (adjusted initial)
open Rule (capacity R)

def tolerance : ℝ := 256/(R:ℝ)^4

theorem positive : 0 < tolerance :=
  div_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by decide +kernel : 0 < R)) _)

theorem bounded : Bounded adjusted Volume.Paper.s.base scale := by
  apply Arithmetic.size le_rfl _ ε_upper N_upper
  · rw [Rule.scale_cast]; exact N_lower
  · rw [Rule.scale_cast]; exact A_upper

theorem cost : 13*capacity*tolerance/Volume.Paper.s.base.N + 6*(capacity*tolerance)
    ≤ 1/(Volume.Paper.m:ℝ) := by
  have pm : (0:ℝ) < Volume.Paper.m := Nat.cast_pos.mpr (by decide +kernel)
  have pr : (0:ℝ) < R := Nat.cast_pos.mpr (by decide +kernel)
  rw [Volume.Paper.width, tolerance]
  have pay : (13*1216+6:ℝ)*capacity*256*Volume.Paper.m ≤ (R:ℝ)^4 := by
    exact_mod_cast (show (13*1216+6:ℕ)*capacity*256*Volume.Paper.m ≤ R^4 by decide +kernel)
  field_simp
  linarith only [pay]

def Ready (D : ℕ) (J : ℝ) : Prop :=
  Arithmetic.Frames adjusted Volume.Paper.s.base scale capacity Volume.Paper.m D J tolerance
    (graph.list Volume.Paper.s initial)

theorem conclude {J₀ : ℕ} (data : ∀ J : ℝ, J₀ ≤ J → 0 < J ∧ Ready D J) :
    Rule.Arithmetic J₀ D := by
  apply Volume.paper
  intro J hj
  obtain ⟨pos,fr⟩ := data J hj
  exact graph.comparison bounded δ_upper Arithmetic.origin positive.le pos cost fr

#print axioms cost
#print axioms conclude
end ErdosWoods.Three.Charts
