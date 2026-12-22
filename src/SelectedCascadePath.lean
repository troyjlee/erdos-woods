import SelectedCascadeGrant
import SelectedCascadeSpread

/-! Active paths. The cumulative score and the reading budget have the same
    perturbation because an active signal and its noise share an edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}

variable (S : P.Schedule v κ)

def corePath (d : D) : Trajectory N where
  B := P.base d
  h := S.h
  pos := S.pos
  off := P.start d
  large := (P.start_gt d).le
  top := Fin.lastCases 0 (P.top d)
  last := Fin.lastCases_last ..

theorem coreCurve (T : ℝ) (d : D) :
    (corePath S d).curve (S.γ d) T = S.curve T d (P.core d) := by
  unfold Mux.Schedule.curve Mux.curve Trajectory.curve
  congr 1
  funext j
  simp [corePath, Mux.level,Mux.core]

/-- Uniform nonnegative floor allowance for all the slots. -/
def room (P : Mux K A J D N) (F : ℝ) :=
  0 ≤ F ∧ ∀ d j, -F ≤ P.top d j

variable (d : D) (u : Fin (N+1) → ℝ) {F : ℝ}

def active (T : ℝ) (F : ℝ) : Flight N :=
  Tilt.path (corePath S d) (S.γ d) u F T

def grant (hc : (P.win d).cut.J = (P.win d).cut.I)
    (ho : (P.win d).slope v κ = 0) (hδ : S.δ d = 0)
    (hF : room P F) (hs : (active S d u T F).Sound) :
    Grant S T d where
  f := active S d u T F
  ok := hs
  curve := coreCurve S T d
  all := hc
  offset := by
    intro j
    change (S.port T d).slope j = ((corePath S d).curve (S.γ d) T).slope _
    rw [coreCurve]
    simp [Mux.Schedule.port, Mux.Schedule.curve, Mux.curve,
      Mux.Schedule.γ,Mux.Schedule.η,hδ,ho]
  reserve := by
    intro j
    change (P.start d - (j.val : ℝ)) * (S.h*T) - F ≤
      (P.start d - (j.val : ℝ)) * (S.h*T) + Fin.lastCases 0 (P.top d) j
    rw [sub_eq_add_neg]
    apply add_le_add le_rfl
    cases j using Fin.lastCases with
    | last => simpa using neg_nonpos.mpr hF.1
    | cast k => simpa using hF.2 d k
  price := fun _ => sub_le_self _ hF.1

#print axioms grant
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
