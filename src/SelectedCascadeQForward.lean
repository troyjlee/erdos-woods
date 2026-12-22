import SelectedCascadeQueue
/-! At later stages the input letter itself is free. All dependencies are strict after rescaling. -/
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


omit [Nonempty X] in
theorem known {a} {q : L.I → L.B} {c : ℝ} (hq : Tiny L q c)
    (hc : 0 < c) (hy : P.sector e = P.sector d)
    (ha : Heard R.env V x (P.sector e) (C.bell (P.start d)) a) :
    H.Due z V x (amplify L q a) :=
  .ready (by
    rw [←hy]
    exact ha.along hq hc (C.bell_radial _) (C.bell_radial _)
      (fun _ hr => le_add_of_nonneg_right (div_nonneg hc.le hr.le)))

theorem letter (hs : V.Sees (Ladder.seed R) x)
    (hy : P.sector e = P.sector d)
    (ht : P.start d < step P e k) :
    H.Due z V x (amplify L (H.key e k) (Tape.input R e k)) := by
  have h := depth (e:=e) (d:=d) (k:=k) (C:=C) (after (C:=C) ht)
  have hF := C.bell_radial (P.start d)
  apply H.known (H.exactKey e k).tiny (by linarith [C.hold (P.start d) e k,C.positive]) hy
  cases k using Fin.lastCases with
  | cast j => exact listen_local hs (source R e j) (clean_input ..) hF h
  | last =>
    rw [Tape.tail]
    have hay := clean_noise R e (Fin.last N)
    have hz := R.at_nIn (World.sees_prod.mp hs).2 ⟨e,Fin.last N,P.core e⟩
    refine ⟨hay,(World.has_tap.mpr ⟨hs.assigns.typed hay.reduced,hz⟩).mono
      (L.win_le_tap hF ?_)⟩
    intro r hr
    have hm := (C.lead e).reserve (Fin.last N)
    rw [(C.lead e).curve] at hm
    exact (h r hr).trans hm


theorem amplify_fragment (hs : V.Sees (Ladder.seed R) x)
    (hy : P.sector e = P.sector d)
    (ht : P.start d < step P e i.castSucc)
    {a} (ha : C.Fragment R z e i a) :
    H.Due z V x (amplify L (H.key e i.castSucc) a) := by

  have hh := H.exactKey e i.castSucc
  rw [lock_after ht] at hh
  have h' := after (C:=C) ht
  induction ha with
  | zero =>
    rw [show amplify L (H.key e i.castSucc) (0 : Batch R) = 0 by funext q u; exact mul_zero _]
    exact .zero
  | add _ _ ih ik => rw [amplify_add]; exact .add ih ik
  | copy b j hb he hu ha hc =>
    rw [←amplify_mul]
    have hg : P.start d + 1 ≤ step P b j.castSucc := h'.trans_eq he
    exact H.known (hh.tiny.mul hu) (by linarith [C.positive]) (hb.trans hy)
      (listen_local hs ha hc (C.bell_radial _) (depth hg))
  | guest b hb he hu =>
    rw [←amplify_mul]
    have hg : P.start d ≤ P.start b := by linarith
    apply H.use (hb.trans hy) (k:=0) (by simpa [step] using hg) (hh.tiny.mul hu)
    rcases hg.eq_or_lt with hg|hg
    · rw [C.root_lock b hg.symm]
      linarith [C.positive]
    rw [lock_after (by simpa [step] using hg)]
    linarith [C.large b,C.positive]
  | relay b j hb he hu =>
    rw [←amplify_mul]
    have hg : P.start d ≤ step P b j.succ := by
      have hh : step P e i.castSucc = step P b j.succ + 1 := by
        simp [step]
        linarith
      linarith
    apply H.use (hb.trans hy) hg (hh.tiny.mul hu)
    rcases hg.eq_or_lt with hg|hg
    · rw [C.join_lock b hg.symm]
      have hx : (C.lead b).f.edge j.succ - C.W ≤ C.demand e b i j := by
        change (flow S C.W C.F T b).edge _ - _ ≤ _
        unfold demand pressure
        dsimp only
        split
        · next h =>
          obtain ⟨h',h''⟩ := Prod.mk.inj h
          rw [h',h'']
          exact sub_le_self _ C.hw

        split
        · exact (sub_le_self _ C.hw).trans ((le_max_right ..).trans
            (le_add_of_nonneg_right (by linarith [C.positive])))
        exact sub_le_sub (le_max_right ..) le_rfl
      linarith [C.reserve,C.positive]
    rw [lock_after hg]
    linarith [C.pos e b i j]

#print axioms amplify_fragment
end Queue
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
