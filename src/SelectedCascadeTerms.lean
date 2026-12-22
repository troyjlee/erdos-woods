import SelectedCascadePressure
import SelectedCascadeLadder

/-! Test the two requests on each row. The second request is harmless
    unless this row can feed a new path on the same page. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ} {T : ℝ}
  {Δ : Finset D} {W F : ℝ}

variable [Fintype D] {U : ℝ}

/-- A finite family of active columns with common allowances. -/
structure Plot (S : P.Schedule v κ) (T : ℝ) (Δ : Finset D) where
  W : ℝ
  F : ℝ
  U : ℝ
  hw : 0 ≤ W
  open' : Opened S Δ F
  net : Network S W F T U
  tax : Δ → ℝ
  large : ∀ e, 10*U ≤ tax e
  gap : ∀ (d e : Δ) i j, step P d i < step P e j → step P d i + 1 ≤ step P e j

namespace Plot
variable (C : Plot S T Δ)

def lead (d : Δ) := C.net.toCushion.pad C.open' C.hw d

def demand (d e : Δ) (i j : Fin N) :=
  pressure S C.W C.F T C.U d i e j

def spare (d : Δ) (i : Fin N) := (C.lead d).f.edge i.succ - 2*C.U

theorem enough (d : Δ) (i : Fin N) : 0 ≤ C.spare d i := by
  apply sub_nonneg.mpr
  exact le_trans (le_add_of_nonneg_right one_pos.le) (C.net.long d _)

theorem reserve : C.W + 1 ≤ C.U := C.net.allowance

theorem strength (d e : Δ) (i j : Fin N) :
    (C.lead d).f.edge i.succ - C.W ≤ C.demand d e i j := by
  change (flow S C.W C.F T d).edge _ - _ ≤ _
  unfold demand pressure
  dsimp only
  split
  · exact sub_le_self _ C.hw
  split
  · have hud := C.reserve
    exact le_trans (sub_le_self _ C.hw) ((le_max_left ..).trans
      (le_add_of_nonneg_right (by linarith [C.hw])))
  exact sub_le_sub (le_max_left ..) le_rfl

theorem pos (d e : Δ) (i j : Fin N) :
    0 < C.demand d e i j := by
  apply lt_of_lt_of_le _ (C.strength ..)
  exact sub_pos.mpr (lt_of_lt_of_le (by linarith [C.hw,C.reserve]) (C.net.long d _))

def Needed (d : Δ) (i : Fin N) (a : ℝ → ℝ) :=
  a = (C.lead d).f.low i.castSucc ∨
  ((∀ r, 0 < r → a r ≤ (C.lead d).f.level i.castSucc) ∧
   (∀ r, 0 < r → a r ≤ (C.lead d).f.level i.castSucc - S.h*T + C.spare d i/r))

theorem input {d e : Δ} {i j : Fin N} {a}
    (he : P.start d - i.val = P.start e - j.val)
    (hn : C.Needed d i a) {r : ℝ} (hr : 0 < r) :
    a r ≤ (C.lead e).f.high j.succ r + C.demand d e i j/r := by
  rcases hn with rfl|⟨_,ha⟩
  · exact C.net.spread d i e j he _ hr
  have h := C.strength d e i j
  have hu := C.reserve
  have hq : (C.lead e).f.rank j.succ ≤ C.U := C.net.rank e _
  have hd : C.spare d i + (C.lead e).f.rank j.succ ≤ C.demand d e i j := by
    unfold spare
    linarith only [h,hq,hu,C.hw]
  have hs := div_le_div_of_nonneg_right hd hr.le
  rw [add_div] at hs
  have hg : (C.lead e).f.level j.succ = (C.lead d).f.level i.castSucc - S.h*T := by
    change (flow S C.W C.F T e).level j.succ = (flow S C.W C.F T d).level _ - _
    rw [Ledger.next]
    simp only [level,step,Fin.val_castSucc,he]
  linarith only [hs,hg,ha r hr,(C.lead e).f.high_end j r]

theorem cover {d : Δ} {i : Fin N} {a}
    (h : C.Needed d i a) {r : ℝ} (hr : 0 < r) :
    a r ≤ (C.lead d).f.level i.castSucc + C.U/r := by
  rcases h with rfl|⟨ha,_⟩
  · exact (C.net.hearing d i).above r hr
  exact (ha r hr).trans (le_add_of_nonneg_right (div_nonneg
    (by linarith [C.reserve,C.hw]) hr.le))

#print axioms input
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
