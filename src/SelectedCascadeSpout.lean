import SelectedCascadeRack
/-! Restoring the initial triangular change of coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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


namespace Rack
variable {C : Plot S T Δ}

inductive Spout (Y : Rack C R) (d : Δ) : Batch R → Prop
  | zero : Spout Y d 0
  | add {a b} : Spout Y d a → Spout Y d b → Spout Y d (a+b)
  | link (e : Δ) {q b} (h : P.sector e = P.sector d)
      (hb : 0 < b) (hq : Tiny L q b)
      (he : (C.lead e).f.curve.Q + (C.lead e).f.edge 0 - C.W ≤ (C.lead d).f.curve.Q + b) :
      Spout Y d (amplify L q (Y.row e))

namespace Spout
variable {Y : Rack C R} {d e : Δ}

omit [Finite X] [Nonempty X] in
theorem sum {α : Type} {s : Finset α} {a : α → Batch R}
    (h : ∀ j ∈ s, Spout Y d (a j)) : Spout Y d (∑ j ∈ s, a j) :=
  sum_induction _ _ (fun _ _ => add) zero h

omit [Finite X] [Nonempty X] in
theorem self {q b} (hb : 0 < b) (hq : Tiny L q b) (he : (C.lead d).f.edge 0 - C.W ≤ b) :
    Spout Y d (amplify L q (Y.row d)) :=
  .link d rfl hb hq (by linarith only [he])

omit [Finite X] [Nonempty X] in
theorem side {q b} (hy : P.sector e = P.sector d)
    (h : (P.base e).lo < (P.base d).lo) (hb : 0 < b) (hq : Tiny L q b) :
    Spout Y d (amplify L q (Y.row e)) := by
  refine .link e hy hb hq ?_
  have h' : (C.lead e).f.curve.Q + (C.lead e).f.edge 0 + C.W ≤ (C.lead d).f.curve.Q :=
    C.net.strict d e h
  linarith only [h',hb,C.hw]

omit [Finite X] [Nonempty X] in
theorem clean {a} (h : Spout Y d a) (hw : 0 < C.W) : Clean L R.env (P.sector d) a := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | link e h hb hq _ =>
    rw [← h]
    exact .scale hq hb (Y.clean hw e 0)

variable [Profiles]

omit [Nonempty X] in
theorem hear {a} (h : Spout Y d a)
    {V : World L.series} {x : V.Val R.Data}
    (hf : ∀ e : Δ, Heard R.env V x (P.sector e) (C.lead e).finalReq (Y.row e)) :
    Heard R.env V x (P.sector d) (R.full d (P.core d)) a := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | link e h hb hq he =>
    rw [← h]
    exact .along hq hb (R.radial_full ..) (C.lead e).radial_final
      (fun r hr => Pad.root_send (C.lead d) (C.lead e) r hr hb.le rfl he) (hf e)

#print axioms hear
end Spout
end Rack
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
