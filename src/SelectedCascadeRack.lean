import SelectedCascadeQResolve
/-! A perturbed triangular recurrence supplies all the requested windows. -/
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
variable {C : Plot S T Δ} (Y : Rack C R)
variable [Profiles]

theorem supplied (hw : 0 < C.W) (hn : 0 < N) (hl : R.live = true) :
    (Y.ladder hw).supplied := by
  intro V x hs d j hst

  have hprev (e : Δ) (i : Fin N) (h : step P e i.succ < Ladder.stage (P := P) (d,j)) :
      Heard R.env V x (P.sector e) ((C.lead e).f.high i.succ) (Y.z e i.succ) := by
    refine ⟨Y.train.clean .., ?_⟩
    have hm : Ladder.stage (P := P) (e,i.succ) = step P e i.succ := by
      simp [Ladder.stage,step]
    simpa only [ladder,Pad.high_succ,adjusted,Fin.succ_ne_zero,↓reduceIte] using
      hst e i.succ (hm.trans_lt h)
  have hnotice (e : Δ) (h : step P d j = P.start e + 1) :
      C.Notice R Y.z V x e := by
    apply Queue.notice Y hs
    intro b k he
    refine ⟨Y.clean hw _ _, ?_⟩
    apply hst
    dsimp [Ladder.stage]
    unfold step at he h
    split_ifs <;> linarith
  change V.Has (L.win (P.sector d) .id 0 ((C.lead d).low j))
    (fun i w => reduce L (Y.adjusted d j) i (x i w))
  by_cases hj : j = 0
  · subst j
    have ht : C.Watch R Y.z V x d := by
      refine ⟨?_,fun _ he => hnotice _ (by simpa [step] using he)⟩
      intro e i hi
      apply hprev
      simp only [Ladder.stage,Fin.val_zero,Nat.cast_zero,sub_zero,↓reduceIte]
      linarith
    obtain ⟨q,a,hq,ha,he⟩ := Y.decomp d
    simp only [Pad.low_zero,adjusted,↓reduceIte,he]
    exact ((ht.self Y.train hl hs hw hq.tiny).add (ha.hear Y.train hn hl hs ht)).2
  have hl' : (C.lead d).low j = (C.lead d).f.low j := by
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact Pad.low_succ ..
  simp only [hl',adjusted,hj,↓reduceIte]
  clear hst

  cases j using Fin.lastCases with
  | last =>
    rw [Y.train.tail]
    exact (tapped hl (C.lead d).toGrant hs _).2
  | cast i =>
    refine (Y.train.hear hl hs (Flight.radial_low (C.lead d).ok _)
      (.inl rfl) ?_).2
    refine ⟨?_,hnotice⟩
    intro e k he
    apply hprev
    simpa only [Ladder.stage,hj,↓reduceIte,add_zero,step] using
      step_precede (d:=d) (e:=e) (i:=i) (j:=k) he

#print axioms supplied
end Rack
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
