import SelectedCascadeGraded
import SelectedCascadePadCost
import SelectedCascadeFlightCost

/-!
  An arbitrary family of active paths, ordered by page levels.
  Slots with the same level may occur, but only earlier
  levels can be used as side information for lower requests.
-/
set_option autoImplicit false
set_option maxHeartbeats 240000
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


structure Ladder (R : S.Run T L) (Δ : Finset D) where
  grants : ∀ d : Δ, Pad S T d
  z : Δ → Fin (N+1) → ∀ k, R.Data k → L.R k
  typed : ∀ (d : Δ) j, ∀ᶠ k in L.U, (R.env k).Typed (P.sector d) (z d j k)

namespace Ladder

variable (C : Ladder R Δ)

def seed (R : S.Run T L) := (R.pages false).prod R.noiseBase

def stage (a : Δ × Fin (N+1)) : ℝ :=
  P.start a.1 - a.2.val + (if a.2 = 0 then 1/2 else 0)

def record (a : Δ × Fin (N+1)) (b : ℝ → ℝ) :
    Read L.series R.env :=
  (L.win (P.sector a.1) .id 0 b).read (C.z a.1 a.2)

def maxReq (a : Δ × Fin (N+1)) := C.record a ((C.grants a.1).high a.2)
def minReq (a : Δ × Fin (N+1)) := C.record a ((C.grants a.1).low a.2)

def supplied : Prop :=
  ∀ (W : World L.series) (x : W.Val R.Data), W.Sees (seed R) x →
    ∀ (d : Δ) (j : Fin (N+1)),
      (∀ (b : Δ) (k : Fin (N+1)), stage (P := P) (b,k) < stage (P := P) (d,j) →
        W.Has (L.win (P.sector b) .id 0 ((C.grants b).high k))
          (fun i w => C.z b k i (x i w))) →
      W.Has (L.win (P.sector d) .id 0 ((C.grants d).low j))
        (fun i w => C.z d j i (x i w))

def recordFee (a : Δ × Fin (N+1)) :=
  (L.win (P.sector a.1) .id 0 ((C.grants a.1).high a.2)).defect
    (L.win (P.sector a.1) .id 0 ((C.grants a.1).low a.2))

theorem upper (h : C.supplied) :
    (seed R ⊔ univ.sup C.maxReq).UB (seed R) (∑ a, C.recordFee a) := by
  apply graded_ub _ _ C.minReq _ (stage (P := P))
  · exact fun a => Probe.read_ub (C.typed a.1 a.2)
      (L.win (P.sector a.1) .id 0 ((C.grants a.1).high a.2))
      (L.win (P.sector a.1) .id 0 ((C.grants a.1).low a.2))
  · rintro ⟨d,j⟩
    apply Read.le_iff.mpr
    intro W x hx
    obtain ⟨hs,ht⟩ := World.sees_sup.mp hx
    refine (World.sees_read (C.typed d j)).mpr ⟨hs.assigns,h W x hs d j ?_⟩
    intro b k hb
    exact ((World.sees_read (C.typed b k)).mp
      ((World.sees_finset_sup.mp ht).2 (b,k) (mem_filter.mpr ⟨mem_univ _,hb⟩))).2

#print axioms upper
end Ladder
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
