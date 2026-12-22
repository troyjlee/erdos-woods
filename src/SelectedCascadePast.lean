import SelectedCascadeShade
/-! Reading later inputs through the shadow of an entering root. -/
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
    {V : World L.series} {x : V.Val R.Data} {d e b : Δ} {i j : Fin N} {f : ℝ → ℝ}


theorem listen_local (hs : V.Sees (Ladder.seed R) x)
    {a : Batch R} (ha : Tape.Local R e i a)
    (hc : Clean L R.env (P.sector e) a)
    (hf : Radial 0 f) (h : ∀ r, 0 < r → f r ≤ (C.lead e).f.level i.castSucc) :
    Heard R.env V x (P.sector e) f a :=
  ⟨hc,(World.has_tap.mpr ⟨hs.assigns.typed hc.reduced,
    ha.receive (C.lead e).toGrant hs⟩).mono (L.win_le_tap hf h)⟩

theorem listen_input (hs : V.Sees (Ladder.seed R) x)
    (C : Plot S T Δ) (hn : 0 < N) {k : Fin (N+1)}
    (ht : P.start d ≤ step P e k) :
    Heard R.env V x (P.sector e) (C.shade d) (Tape.input R e k) := by
  have h := fun r hr => C.shade_le hn ht (r:=r) hr
  have hF := C.radial_shade d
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

theorem Fragment.observe (hs : V.Sees (Ladder.seed R) x) (hn : 0 < N)
    (hw : C.Watch R z V x d) (ht : P.start d ≤ step P e i.castSucc)
    {a} (ha : C.Fragment R z e i a)
    (ih : ∀ (b : Δ) (j : Fin N), P.start e - i.val = P.start b - j.val →
      P.start d ≤ step P b j.succ →
      Heard R.env V x (P.sector b) (C.shade d) (z b j.succ))
    (ig : ∀ b : Δ, step P e i.castSucc = P.start b + 1 → P.start d ≤ P.start b →
      Heard R.env V x (P.sector b) (C.shade d) (z b 0)) :
    Heard R.env V x (P.sector e) (C.shade d) a := by
  induction ha with
  | zero => exact .zero
  | add _ _ ha hb => exact ha.add hb
  | copy b j hb he hu ha hc =>
    rw [← hb]
    have h' : P.start d ≤ step P b j.castSucc := ht.trans_eq he
    have h₀ := listen_local hs ha hc (C.radial_shade d)
      (fun _ hr => C.shade_le hn h' hr)
    exact .along hu C.positive (C.radial_shade _) (C.radial_shade _)
      (fun _ hr => le_add_of_nonneg_right (div_nonneg C.positive.le hr.le)) h₀
  | guest b hb he hu =>
    rw [← hb]
    by_cases hv : P.start d ≤ P.start b
    · have hp : 0 < C.tax b + 4*C.U := by linarith [C.large b,C.positive]
      exact .along hu hp (C.radial_shade _) (C.radial_shade _)
        (fun _ hk => le_add_of_nonneg_right (div_nonneg hp.le hk.le)) (ig b he hv)
    have hj : P.start d = P.start b + 1 := by
      have h := C.gap b d 0 0 (by simpa [step] using lt_of_not_ge hv)
      simp [step] at h
      exact le_antisymm (ht.trans_eq he) h
    exact (hw.2 b hj).telegraph (C.radial_shade _) hu fun r hr => by
      rw [C.edgeLevel_eq (d:=e) (e:=b) he]
      exact (C.shade_le hn ht hr).trans
        (le_add_of_nonneg_right (div_nonneg C.positive.le hr.le))
  | relay b j hb he hu =>
    rw [← hb]
    rcases le_total (step P b j.succ) (P.start d) with hr|hr
    · exact .along hu (C.pos ..) (C.radial_shade _) (Flight.radial_high (C.lead b).ok _)
        (fun _ hk => C.shade_edge hn ht he hk) (hw.1 b j hr)
    exact .along hu (C.pos ..) (C.radial_shade _) (C.radial_shade _)
      (fun _ hk => le_add_of_nonneg_right (div_nonneg (C.pos ..).le hk.le)) (ih b j he hr)

theorem Train.observe (hz : C.Train R z) (hs : V.Sees (Ladder.seed R) x)
    (hn : 0 < N) (hw : C.Watch R z V x d) {k : Fin (N+1)} (ht : P.start d ≤ step P e k) :
    Heard R.env V x (P.sector e) (C.shade d) (z e k) := by
  revert ht
  refine ordered (α := Δ × Fin (N+1)) (fun a => step P a.1 a.2)
    (fun a => P.start d ≤ step P a.1 a.2 →
      Heard R.env V x (P.sector a.1) (C.shade d) (z a.1 a.2)) ?_ (e,k)
  rintro ⟨c,j⟩
  cases j using Fin.lastCases with
  | last =>
    intro _ hc
    exact (hz.tail c).symm ▸ listen_input hs C hn (e:=c) (k:=Fin.last N) hc
  | cast i =>
    intro ih hc
    change Heard _ _ _ _ _ (z c i.castSucc)
    obtain ⟨a,ha,he⟩ := hz.send c i
    rw [he]
    exact (listen_input hs C hn hc).add
      (ha.observe hs hn hw hc (fun p j hj =>
        ih (p,j.succ) (step_precede (d:=c) (e:=p) (i:=i) (j:=j) hj))
        (fun b hb h' => ih (b,0) (by simp [step] at hb ⊢; linarith)
          (by simpa [step] using h')))

#print axioms Train.observe
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
