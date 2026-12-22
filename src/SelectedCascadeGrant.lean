import SelectedCascadeRequests

/-! Tie the lower profiles to actual page readings, including terminal noise. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}

structure Grant (S : Mux.Schedule P v κ) (T : ℝ) (i : D) where
  f : Flight N
  ok : f.Sound
  curve : f.curve = S.curve T i (P.core i)
  all : (P.win i).cut.J = (P.win i).cut.I
  offset : ∀ j : Fin N, (S.port T i).slope j = f.curve.slope j.castSucc
  reserve : ∀ j, f.level j ≤ f.curve.level j
  price : ∀ j, f.level j.castSucc ≤ (S.port T i).level j

variable {i : D} (G : Grant S T i)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  (R : S.Run T L)
  {W : World L.series}

omit [Fintype J] [Finite X] [Nonempty X] in
theorem Grant.noise [L.WindowLaws] (j) {x}
    (h : W.Sees R.noiseBase x) :
    W.Has (L.win (P.sector i) .id 0 (G.f.low j))
      (R.nIn W x ⟨i,j,P.core i⟩) := by
  apply Flight.from_noise G.ok j (G.reserve j)
  · exact (R.typed_nIn h _).mono (P.win i).cut.le
  · rw [G.curve]
    exact R.at_nIn h _

theorem Grant.signal [Profiles] (j : Fin N) {x}
    (h : W.Sees (R.pages false) x) :
    W.Has (L.win (P.sector i) .id 0 (G.f.low j.castSucc))
      (R.sIn W x i j) := by
  obtain ⟨hb,hs⟩ := (R.sees_pages false).mp h
  refine Flight.from_signal G.ok _ (G.price j) ((R.ok.port i).level j)
    (R.typed_sIn hb i j) (R.at_sIn hb i j)
    (u := R.sigCoeff i j) ?_ ?_
  · rw [← G.offset]
    exact R.val_sigCoeff _ _
  · have e : (P.win i).cut = Cut.full (P.sector i) := by
      exact Cut.ext rfl G.all
    specialize hs i j
    rw [Mux.Schedule.Run.channel, Port.channel_upper, e, ScaledModel.view_full] at hs
    rw [G.curve]
    exact hs

#print axioms Grant.signal
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
