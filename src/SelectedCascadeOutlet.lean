import SelectedCascadeSpout
import SelectedCascadeAccount

/-! The realised output before and after reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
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
variable {C : Plot S T Δ}

structure Outlet (Y : Rack C R) where
  x : D → Batch R
  selected (d : Δ) : Y.Spout d (x d)
  other (d : D) : d ∉ Δ → ∀ k : L.ι, x d k.1 = R.lifted d k

namespace Outlet
variable {Y : Rack C R} (Q : Y.Outlet)

def y (d : D) := reduce L (Q.x d)

omit [Finite X] [Nonempty X] in
theorem typed (hw : 0 < C.W) (d : D) (k : L.ι) : (R.env k).Typed (P.sector d) (Q.x d k.1) := by
  by_cases h : d ∈ Δ
  · exact ((Q.selected ⟨d,h⟩).clean hw).typed k
  rw [Q.other d h k]
  exact R.typed_lifted d k

variable [Profiles]

def emission (hw : 0 < C.W) : (Y.ladder hw).Emission where
  y := Q.y
  typed d := .of_forall fun k _ _ h => congrArg (L.red k) (Q.typed hw d k h)
  same d hd := (R.lift d).mono fun k hk => funext fun i => by
    change L.red k (Q.x d k.1 i) = _
    rw [Q.other d hd k]
    exact (hk i).2
  head V x _ hs d := by
    refine ((Q.selected d).hear (x:=x) ?_).2
    intro e
    exact ⟨Y.clean hw e 0,hs e⟩

def output (hw : 0 < C.W) : (Y.ladder hw).Lift (Q.emission hw) where
  x := Q.x
  typed d := .of_forall (Q.typed hw d)
  reduced d := by
    by_cases h : d ∈ Δ
    · exact (((Q.selected ⟨d,h⟩).clean hw).code).mono fun _ hk i => ⟨hk i,rfl⟩
    refine (R.lift d).mono fun k hk i => ⟨?_, rfl⟩
    rw [Q.other d h k]
    exact (hk i).1

open Asymptotic

theorem bound [Bose] [Costs] (hw : 0 < C.W) (hn : 0 < N)
    (hl : R.live = true) {ε : ℝ} (he : settled S T ε) :
    (Q.output hw).rate - P.baseline S.h T L R.b - const L.u (R.protocol - P.correction v κ S.β) ≤
      const L.u ε :=
  (Q.output hw).bound (Y.supplied hw hn hl) he

#print axioms bound
end Outlet
end Rack
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
