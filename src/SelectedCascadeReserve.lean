import SelectedCascadePast
/-! A scale for the extra readings needed by an interior row at an earlier root. -/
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


variable (C : Plot S T Δ)

def lock (t : ℝ) (e : Δ) (j : Fin (N+1)) :=
  if step P e j = t then if j = 0 then C.tax e else (C.lead e).f.edge j + 2*C.U
  else 6*C.U

omit [Finite X] [Nonempty X] [Fintype J] in
theorem hold (t e j) : 4*C.U ≤ C.lock t e j := by
  unfold lock
  split_ifs
  · linarith [C.large e,C.positive]
  · have he : 2*C.U+1 ≤ (C.lead e).f.edge j := C.net.long _ _
    linarith
  linarith [C.positive]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem root_lock (e : Δ) {t} (he : P.start e = t) : C.lock t e 0 = C.tax e := by
  simp [lock,step,he]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem join_lock (e : Δ) {t} {j : Fin N} (he : step P e j.succ = t) :
    C.lock t e j.succ = (C.lead e).f.edge j.succ + 2*C.U := by
  simp [lock,he]

end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
