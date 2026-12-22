import SelectedCascadeBridge
/-! A sufficient system of lower bounds on the rescaled edge scores. -/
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

def pressure (S : P.Schedule v κ) (W F T U : ℝ) (d : D) (i : Fin N) (e : D) (j : Fin N) : ℝ :=
  let a := (flow S W F T d).edge i.succ
  let b := (flow S W F T e).edge j.succ
  if (d,i) = (e,j) then a
  else if (P.band d i).hi = (P.band e j).hi then max a b + 2*U
  else max a b - W

structure Network (S : P.Schedule v κ) (W F T U : ℝ) : Prop extends Cushion S W F T U where
  spread : ∀ d (i : Fin N) e (j : Fin N),
    P.start d - i.val = P.start e - j.val → (flow S W F T d).Reaches i (flow S W F T e) j
      (pressure S W F T U d i e j)
  cross : ∀ d e (i : Fin N),
    (P.band e i).lo < (P.base d).lo → P.start d = P.start e - i.val → Bridge S W F T U d e i
  strict : ∀ d e, (P.base e).lo < (P.base d).lo →
    (flow S W F T e).curve.Q + (flow S W F T e).edge 0 + W ≤ (flow S W F T d).curve.Q

variable (S : P.Schedule v κ) (F U : ℝ)

theorem eventually_press (hW : 0 ≤ W) {d e : D} {i j : Fin N}
    (hs : P.start d - i.val = P.start e - j.val) :
    ∀ᶠ T in atTop, Cushion S W F T U →
      (flow S W F T d).Reaches i (flow S W F T e) j (pressure S W F T U d i e j) := by
  unfold pressure
  dsimp only
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact .of_forall fun _ c => Flight.diagonal (c.ready _) _ le_rfl
  split
  · exact .of_forall fun t c => Flight.forward (c.hearing d i)
      (by simp only [level,step,Fin.val_castSucc,hs]) (by
        have hw : (flow S W F t e).rank j.castSucc ≤ U := c.rank e _
        linarith only [hw,le_max_right ((flow S W F t d).edge i.succ)
          ((flow S W F t e).edge j.succ)])
  next h =>
    have hx := Tilt.eventually_spread (corePath S d) (S.γ d) (weight P W d) F
      (corePath S e) (S.γ e) (weight P W e) i j rfl hs
      (fun k => hW.trans_lt (spare (P:=P) hW d k)) (a:=W) h
      (fun hk => less (P:=P) hW (d:=d) (e:=e) (i:=i) (k:=j) hk)
    filter_upwards [hx] with t ht
    intro c
    apply ht
    · exact sub_nonneg.mpr (le_max_of_le_left
        (le_trans (by linarith [c.allowance]) (c.long _ _)))
    · exact sub_le_sub (le_max_left ..) le_rfl
    · exact sub_le_sub (le_max_right ..) le_rfl

theorem network (hW : 0 ≤ W) :
    ∃ U, ∀ᶠ t in atTop, Network S W F t U := by
  obtain ⟨U,hU⟩ := uniform S F hW
  refine ⟨U,?_⟩
  have h := eventually_all.mpr fun d => eventually_all.mpr fun i =>
    eventually_all.mpr fun e => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_press S F U hW (d:=d) (i:=i) (e:=e) (j:=j) a
  have k := eventually_all.mpr fun d => eventually_all.mpr fun e =>
    eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_bridge S W F U (d:=d) (e:=e) (i:=i) a b
  have r := eventually_all.mpr fun d => eventually_all.mpr fun e =>
    eventually_all.mpr fun a => topGap S W F (d:=e) (e:=d) a W
  filter_upwards [hU,h,k,r] with t ht hp hk hr
  exact ⟨ht,fun d i e j a => hp d i e j a ht,hk,hr⟩

#print axioms network
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
