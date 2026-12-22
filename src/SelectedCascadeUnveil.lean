import SelectedCascadeFee
import OAI.NumberTheory.Beal.Sensor.Send

/-! Reading out the root of each path. -/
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
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}


namespace Ladder
variable (C : Ladder R Δ)

/-- Reduced observations, with gauge removed. -/
structure Emission where
  y : D → ∀ k, R.Data k → L.R k
  typed : ∀ d, ∀ᶠ k in L.U, (R.env k).Typed (P.sector d) (y d k)
  same : ∀ d ∉ Δ, ∀ᶠ k in L.U, y d k = R.mix d k
  head : ∀ (W : World L.series) (x : W.Val R.Data), W.Sees (seed R) x →
    (∀ d : Δ, W.Has (L.win (P.sector d) .id 0 (C.grants d).finalReq)
      (fun k w => C.z d 0 k (x k w))) →
    ∀ d : Δ, W.Has (L.win (P.sector d) .id 0 (R.full d (P.core d)))
      (fun k w => y d k (x k w))

def heard (E : C.Emission) (d : D) :=
  ((L.win (P.sector d) .id 0 (R.full d (P.core d))).read (E.y d) : Read L.series R.env)

def feed (E : C.Emission) := R.base ⊔ univ.sup (C.heard E)

variable [Profiles]

theorem reveal (E : C.Emission) (d : D) :
    C.heard E d ≤ C.combined := by
  by_cases h : d ∈ Δ
  · refine Read.le_iff.mpr fun W x hx => ?_
    obtain ⟨hs,hu⟩ := World.sees_sup.mp (World.sees_sup.mp hx).1
    refine (World.sees_read (E.typed d)).mpr ⟨hs.assigns, E.head W x hs ?_ ⟨d,h⟩⟩
    intro b
    exact ((World.sees_read (C.typed b 0)).mp
      ((World.sees_finset_sup.mp hu).2 (b,0) (mem_univ _))).2
  · rw [heard, Probe.read_congr (E.typed d) (E.same d h)]
    refine le_sup_of_le_right ?_
    have h' : R.send d (R.full d) ≤ passive R Δ :=
      le_sup (f := fun i => R.send i (R.full i)) (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    rw [R.send_full] at h'
    exact h'

theorem feed_le (E : C.Emission) : C.feed E ≤ C.combined := by
  refine sup_le ?_ (Finset.sup_le fun d _ => C.reveal E d)
  refine le_sup_of_le_left (le_sup_of_le_left ?_)
  exact le_trans (b := R.transcript R.cap) le_sup_left R.cap_upper

theorem feed_cost [Bose] (h : C.supplied) (E : C.Emission) :
    (C.feed E).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact ((C.charge h).mono (C.feed_le E) le_rfl).cost

#print axioms feed_cost
end Ladder
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
