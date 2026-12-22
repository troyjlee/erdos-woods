import SelectedCascadeSlot
import SelectedCascadeEliminate
/-! The allowed additions to a vector of current inputs:
    copies of a local letter, multiplied by a small scalar,
    and the incoming columns with a controlled score. -/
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


abbrev Wave (R : S.Run T L) (Δ : Finset D) :=
  Δ → Fin (N+1) → Batch R

inductive Fragment (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ) (d : Δ) (i : Fin N) :
    Batch R → Prop where
  | zero : Fragment C R z d i 0
  | add {a b} : Fragment C R z d i a → Fragment C R z d i b → Fragment C R z d i (a+b)
  | copy (e : Δ) (j : Fin N) {q a} (h : P.sector e = P.sector d)
      (h' : P.start d - i.val = P.start e - j.val)
      (hu : Tiny L q C.U) (ha : Local R e j a) (hc : Clean L R.env (P.sector e) a) :
      Fragment C R z d i (amplify L q a)
  | relay (e : Δ) (j : Fin N) {q} (h : P.sector e = P.sector d)
      (h' : P.start d - i.val = P.start e - j.val)
      (hu : Tiny L q (C.demand d e i j)) :
      Fragment C R z d i (amplify L q (z e j.succ))

  | guest (e : Δ) {q} (h : P.sector e = P.sector d)
      (h' : step P d i.castSucc = P.start e + 1)
      (hu : Tiny L q (C.tax e + 4*C.U)) :
      Fragment C R z d i (amplify L q (z e 0))

structure Train (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ) : Prop where
  tail (d) : z d (Fin.last N) = Tape.input R d (Fin.last N)
  send (d) (i : Fin N) :
    ∃ a, Fragment C R z d i a ∧ z d i.castSucc = Tape.input R d i.castSucc + a

variable {C : Plot S T Δ} {z : Wave R Δ} {d : Δ} {i : Fin N}

omit [Finite X] [Nonempty X] in
theorem Fragment.sum {α : Type} {s : Finset α} {a : α → Batch R}
    (h : ∀ j ∈ s, Fragment C R z d i (a j)) :
    Fragment C R z d i (∑ j ∈ s, a j) :=
  sum_induction _ _ (fun _ _ => add) zero h

omit [Finite X] [Nonempty X] in
theorem Fragment.clean {a} (h : C.Fragment R z d i a)
    (hz : ∀ (e : Δ) (j : Fin N), P.start d - i.val = P.start e - j.val →
        Clean L R.env (P.sector e) (z e j.succ))
    (hg : ∀ (e : Δ), step P d i.castSucc = P.start e + 1 →
        Clean L R.env (P.sector e) (z e 0)) :
    Clean L R.env (P.sector d) a := by
  induction h with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | copy e j h _ hu _ hc =>
    rw [← h]
    exact .scale hu (by linarith [C.hw,C.reserve]) hc
  | relay e j h h' hu =>
    rw [← h]
    exact .scale hu (C.pos ..) (hz e j h')

  | guest e h h' hu =>
    rw [← h]
    exact .scale hu (by linarith [C.large e,C.hw,C.reserve]) (hg e h')

#print axioms Fragment.clean
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
