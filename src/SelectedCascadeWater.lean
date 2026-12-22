import SelectedCascadeTransit
/-! Realize the receiving condition on arbitrary column pages and at frozen outputs. -/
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
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


namespace Plot
variable {C : Plot S T Δ}
namespace Installed
variable (I : Installed C R)

theorem live (e : Hop Δ N) :
    Sink C I.forward (P.sector e.1) ((board P Δ).age (src e)) (C.debit e)
      (Fragment C R I.wave e.1 e.2) := by
  refine ⟨.zero, .add,?_,?_⟩
  · intro f a q hs ht ha hc hq
    exact .copy f.1 f.2 hs ht.symm (hq.mono (by linarith [C.positive,C.debit_pos e])) ha hc
  intro j q hs ht hq
  cases j using hop_cases with
  | hr d =>
    rw [amount_root] at hq
    rw [Board.age_root] at ht
    exact .guest d hs ht.symm (hq.mono (by linarith [C.debit_pos e]))
  | hs f =>
    have he := (board P Δ).des f
    exact .relay f.1 f.2 hs (ht.symm.trans he.symm) (hq.mono (C.relay e f))

theorem frozen (d : Δ) {t} (ht : P.start d < t)
    (h : t ∈ univ.image ((board P Δ).age (N:=N))) :
    Sink C I.forward (P.sector d) t 0 (Spur C R I.wave d) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have hgap : P.start d + 1 ≤ (board P Δ).age j := by
    have ha : step P d 0 = P.start d := by simp [step]
    rw [←ha] at ht ⊢
    exact C.gap d j.1 _ j.2 ht
  refine ⟨.zero, .add,?_,?_⟩
  · intro e a q hs he ha hc hq
    exact .letter e.1 e.2 hs (hgap.trans he.ge) (by simpa using hq) ha hc
  intro k q hs he hq
  have hl : P.start d ≤ (board P Δ).age k := by linarith only [he,hgap]
  change P.start d ≤ step P k.1 k.2 at hl
  refine .path k.1 k.2 hs hl (hq.mono ?_)
  rw [lock,amount,zero_add]
  have hpos : 2*C.U+1 ≤ (C.lead k.1).f.edge k.2 := C.net.long _ _
  split_ifs <;> linarith [C.large k.1,C.positive]

#print axioms live
#print axioms frozen
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
