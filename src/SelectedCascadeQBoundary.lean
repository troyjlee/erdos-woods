import SelectedCascadeQForward
/-! At an entry root recover the unperturbed column from the paid row. -/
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


variable [Profiles] {C : Plot S T Δ} {V : World L.series} {x : V.Val R.Data}
  {d e b : Δ} {i j : Fin N} {k : Fin (N+1)} {z : Wave R Δ}

namespace Queue
variable (H : Queue C R d)


theorem spur (h : C.Cover) (hs : V.Sees (Ladder.seed R) x)
    (hy : P.sector e = P.sector d) (he : P.start e = P.start d)
    {a q} (hq : Tiny L q (C.tax e - C.W)) (ha : C.Spur R z e a) :
    H.Due z V x (amplify L q a) := by
  have hp : 0 < C.tax e - C.W := by linarith [C.large e,C.positive,C.reserve]
  induction ha with
  | zero =>
    rw [show amplify L q (0 : Batch R) = 0 by funext i k; exact mul_zero _]
    exact .zero
  | add _ _ ih ik => rw [amplify_add]; exact .add ih ik
  | letter b j hb ht hu ha hc =>
    rw [←amplify_mul]
    rw [he] at ht
    exact H.known (hq.mul hu) (by linarith [C.positive]) (hb.trans hy)
      (listen_local hs ha hc (C.bell_radial _) (depth ht))
  | path b j hb ht hu =>
    rw [←amplify_mul]
    rw [he] at ht hu
    exact H.use (hb.trans hy) ht (hq.mul hu) (by linarith)
  | side b j hb ht hi hv hp hu =>
    rw [←amplify_mul]
    have hg : P.start d = step P b j.castSucc := he.symm.trans ht
    apply H.use (hb.trans hy) hg.le (hq.mul hu)
    rw [←he]
    exact (h.side _ _ _ hi hv ht).trans_lt (lt_add_of_pos_right _ hp)

theorem root (Y : Rack C R) (hs : V.Sees (Ladder.seed R) x)
    (hy : P.sector e = P.sector d) (he : P.start e = P.start d)
    (hv : Heard R.env V x (P.sector e) (C.lead e).finalReq (Y.row e)) :
    H.Due Y.z V x (H.fed Y.z (e,0)) := by
  obtain ⟨q,a,hq,ha,hd⟩ := Y.decomp e
  have hp : 0 < C.tax e - C.W := by linarith [C.large e,C.positive,C.reserve]
  have hk := H.exactKey e 0
  rw [C.root_lock e he] at hk
  let c := H.key e 0 * q⁻¹
  have hc : Tiny L c (C.tax e - C.W) := hk.tiny.mul hq.inv.tiny
  have hx : H.fed Y.z (e,0) = amplify L c (Y.row e) + amplify L (-c) a := by
    rw [hd,amplify_add]
    unfold c
    rw [amplify_mul,hq.cancel,add_assoc,←add_amplify,add_neg_cancel,amplify_zero,add_zero]
    rfl
  rw [hx]
  refine Weave.add (.ready ?_) (H.spur Y.cover hs hy he hc.neg ha)
  rw [← hy,← he]
  exact hv.along hc hp (C.bell_radial _) (C.lead e).radial_final (Y.cover.deep e)

omit [Nonempty X] in
theorem interior (Y : Rack C R)
    (hy : P.sector e = P.sector d) (he : step P e j.succ = P.start d)
    (hv : Heard R.env V x (P.sector e) ((C.lead e).f.high j.succ) (Y.z e j.succ)) :
    H.Due Y.z V x (H.fed Y.z (e,j.succ)) := by
  have hk := H.exactKey e j.succ
  rw [C.join_lock e he] at hk

  have hh : C.edgeLevel (P.start d) = (C.lead e).f.level j.castSucc := by
    apply C.edgeLevel_eq
    rw [←he]
    simp [step]
    ring
  have hl : 2*C.U+1 ≤ (C.lead e).f.edge j.succ := C.net.long _ _
  have hp : 0 < (C.lead e).f.edge j.succ + 2*C.U := by linarith [C.positive]
  apply Weave.ready
  rw [←hy]
  refine hv.along hk.tiny hp (C.bell_radial _) (Flight.radial_high (C.lead e).ok _) ?_
  intro r hr
  refine max_le (add_nonneg (Flight.high_nonneg ..) (div_nonneg hp.le hr.le)) ?_
  rw [hh,add_div,mul_div_assoc]
  have h' : (C.lead e).f.rank j.castSucc ≤ C.U := C.net.rank e _
  linarith only [(C.lead e).f.high_start j r,div_le_div_of_nonneg_right h' hr.le,
    div_pos C.positive hr]

#print axioms root
end Queue
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
