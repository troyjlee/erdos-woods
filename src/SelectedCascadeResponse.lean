import SelectedCascadeNotice

/-! An activated path supplies its own lower request and all supplemental
    requests needed by the entering rows. -/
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
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}
namespace Plot
open Tape


variable [Profiles] {C : Plot S T Δ} {z : Wave R Δ}
    {V : World L.series} {x : V.Val R.Data} {d : Δ} {i : Fin N} {f : ℝ → ℝ}

def Prior (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ)
    (V : World L.series) (x : V.Val R.Data) (d : Δ) (i : Fin N) :=
  (∀ (e : Δ) (j : Fin N), P.start d - i.val = P.start e - j.val →
    Heard R.env V x (P.sector e) ((C.lead e).f.high j.succ) (z e j.succ)) ∧
  (∀ e : Δ, step P d i.castSucc = P.start e + 1 → C.Notice R z V x e)

theorem Fragment.hear {a} (h : C.Fragment R z d i a) (hs : V.Sees (Ladder.seed R) x)
    (hf : Radial 0 f) (hn : C.Needed d i f) (hz : C.Prior R z V x d i) :
    Heard R.env V x (P.sector d) f a := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | relay e j h h' hu =>
    rw [← h]
    exact .along hu (C.pos ..) hf (Flight.radial_high (C.lead e).ok _)
      (fun _ hr => C.input h' hn hr) (hz.1 e j h')
  | guest e h h' hu =>
    rw [←h]
    exact (hz.2 e h').telegraph hf hu (fun r hr => by
      rw [C.edgeLevel_eq (d:=d) (e:=e) h']
      exact C.cover hn hr)
  | copy e j h h' hu ha hc =>
    have he : (C.lead d).f.level i.castSucc = (C.lead e).f.level j.castSucc := by
      change (flow S C.W C.F T d).level _ = (flow S C.W C.F T e).level _
      simp only [level,step,Fin.val_castSucc,h']
    rw [← h]
    exact .direct hu (by linarith [C.hw,C.reserve]) hf (C.net.large e j.castSucc)
      (fun _ hr => he ▸ C.cover hn hr) hc hs.assigns (ha.receive (C.lead e).toGrant hs)

theorem Train.hear (h : C.Train R z) (hl : R.live = true) (hs : V.Sees (Ladder.seed R) x)
    (hf : Radial 0 f) (hn : C.Needed d i f) (hz : C.Prior R z V x d i) :
    Heard R.env V x (P.sector d) f (z d i.castSucc) := by
  obtain ⟨a,ha,he⟩ := h.send d i
  rw [he]
  exact (Tape.extra hs hl hf hn).add (ha.hear hs hf hn hz)

theorem Train.supply (h : C.Train R z) (hl : R.live = true) (hs : V.Sees (Ladder.seed R) x)
    (hz : C.Prior R z V x d i) :
    Passage.Supplied V (P.sector d) (fun k w => reduce L (z d i.castSucc) k (x k w))
      ((C.lead d).f.level i.castSucc) ((C.lead d).f.level i.castSucc - S.h*T) (C.spare d i) :=
  fun _ ha hp hq => (h.hear hl hs ha (Or.inr ⟨hp,hq⟩) hz).2

#print axioms Train.supply
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
