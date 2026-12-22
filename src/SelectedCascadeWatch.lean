import SelectedCascadeResponse

/-! What an entering row can read from the existing paths on its page.
    Equal lower endpoints need no projection. -/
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


def Watch (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ)
    (V : World L.series) (x : V.Val R.Data) (d : Δ) :=
  (∀ (e : Δ) (i : Fin N), step P e i.succ ≤ P.start d →
    Heard R.env V x (P.sector e) ((C.lead e).f.high i.succ) (z e i.succ)) ∧
  (∀ e : Δ, P.start d = P.start e + 1 → C.Notice R z V x e)

variable {C : Plot S T Δ} {z : Wave R Δ}
    {V : World L.series} {x : V.Val R.Data} {d e : Δ} {i : Fin N}

omit [Finite X] [Nonempty X] in
theorem Watch.prior (h : C.Watch R z V x d)
    (he : P.start d = P.start e - i.val) : C.Prior R z V x e i :=
  ⟨fun _ _ h' => h.1 _ _ (le_trans (step_precede (d:=e) (i:=i) h').le he.ge),
    fun b h' => h.2 b (he.trans h')⟩

variable [Profiles]

theorem Watch.mix (h : C.Watch R z V x d) (hz : C.Train R z)
    (hl : R.live = true) (hs : V.Sees (Ladder.seed R) x) {q : L.I → L.B} {b : ℝ}
    (hb : 0 < b) (hq : Tiny L q b)
    (he : P.start d = P.start e - i.val) (hi : i.castSucc ≠ 0)
    (hw : (P.band e i).lo < (P.base d).lo) (hy : P.sector e = P.sector d) :
    Heard R.env V x (P.sector d) (C.lead d).initial (amplify L q (z e i.castSucc)) := by
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have step' : step P e j.succ ≤ P.start d := by
    rw [hj,step,he]
    exact le_rfl
  have hk : Heard R.env V x (P.sector e) ((C.lead e).f.high i.castSucc) (z e i.castSucc) := by
    rw [← hj]; exact h.1 e j step'
  have hs' := hz.supply hl hs (h.prior he)
  have hf := C.net.cross d e i hw he j hj C.net.toCushion Δ C.open' C.hw d.property e.property
  rw [← hy]
  refine Heard.lifted hq hb hk.1 fun _ hu => Passage.pass (C.net.large e i.castSucc)
    ?_ (C.enough e i) (C.lead d).radial_initial
    (Flight.radial_high (C.lead e).ok _) (fun r hr =>
      (hf r hr).trans (le_add_of_nonneg_right (div_nonneg hb.le hr.le))) hu hk.2 hs'
  rw [← Ledger.next]
  exact C.net.large _ _

theorem Watch.self (h : C.Watch R z V x d) (hz : C.Train R z)
    (hl : R.live = true) (hs : V.Sees (Ladder.seed R) x)
    {q : L.I → L.B} (hw : 0 < C.W) (hq : Tiny L q C.W) :
    Heard R.env V x (P.sector d) (C.lead d).initial (amplify L q (z d 0)) := by
  refine Heard.along hq hw (C.lead d).radial_initial
    (Flight.radial_low (C.lead d).ok 0) (fun _ hr => (C.lead d).raised hr) ?_
  generalize he : (0 : Fin (N+1)) = i
  cases i using Fin.lastCases with
  | last =>
    rw [hz.tail]
    exact tapped hl (C.lead d).toGrant hs _
  | cast i =>
    have hi := congrArg Fin.val he
    refine hz.hear hl hs (Flight.radial_low (C.lead d).ok _) (.inl rfl) (h.prior ?_)
    simp [show i.val = 0 from hi.symm]

#print axioms Watch.mix
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
