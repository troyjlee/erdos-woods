import SelectedCascadeSpur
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


structure Cover (C : Plot S T Δ) : Prop where
  deep : ∀ (e : Δ) (r : ℝ), 0 < r →
    C.bell (P.start e) r ≤ (C.lead e).finalReq r + (C.tax e - C.W)/r
  side : ∀ (d e : Δ) (j : Fin N), j.castSucc ≠ 0 →
    (P.band e j).lo < (P.base d).lo → P.start d = P.start e - j.val →
    C.lock (P.start d) e j.castSucc ≤ C.tax d - C.W

structure Rack (C : Plot S T Δ) (R : S.Run T L) where
  z : Wave R Δ
  train : C.Train R z
  row : Δ → Batch R
  cover : Cover C
  decomp (d : Δ) : ∃ q a, Peg L q C.W ∧ C.Spur R z d a ∧
    row d = amplify L q (z d 0) + a

namespace Rack
variable {C : Plot S T Δ} (Y : Rack C R)

def adjusted (d : Δ) (j : Fin (N+1)) : Batch R :=
  if j = 0 then Y.row d else Y.z d j

omit [Finite X] [Nonempty X] in
theorem clean (hw : 0 < C.W) (d : Δ) (j : Fin (N+1)) :
    Clean L R.env (P.sector d) (Y.adjusted d j) := by
  unfold adjusted
  split
  · obtain ⟨q,a,hq,ha,he⟩ := Y.decomp d
    rw [he]
    exact (Clean.scale hq.tiny hw (Y.train.clean ..)).add (ha.clean Y.train)
  exact Y.train.clean d j

def ladder (hw : 0 < C.W) : Ladder R Δ where
  grants := C.lead
  z d j := reduce L (Y.adjusted d j)
  typed d j := (Y.clean hw d j).reduced

variable [Profiles]

end Rack
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
