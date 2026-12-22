import SelectedCascadeOutlet
import SelectedCascadePulse
/-! Identifying the cost of a polynomial input at the laboratory
    samples with its realised power observations. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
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

namespace Rack.Outlet
variable {C : Plot S T Δ} {Y : Rack C R} (Q : Y.Outlet)

omit [Finite X] [Nonempty X] in
theorem safe (hw : 0 < C.W) (m : L.I) (d : D) (x : P.Assign (R.b m)) :
    (L.lab m).av (R.gauge d m * Q.x d m x) ≤ 1 := by
  by_cases hd : d ∈ Δ
  · have hq := (L.lab m).av_le_one (((Q.selected ⟨d,hd⟩).clean hw).safe m x)
    rw [map_mul,R.av_gauge]
    refine (mul_le_of_le_one_left ((L.lab m).av.nonneg _) ?_).trans hq
    rw [Real.exp_le_one_iff,neg_nonpos]
    exact (div_pos (P.floorScore_pos S.pos R.ok.t_pos d) (L.b_pos m)).le
  let k : L.ι := (m,0,∅)
  rw [show Q.x d m = R.lifted d k from Q.other d hd k]
  exact (R.scaled d k x).symm ▸ R.sensed_integral d m x

variable [Profiles]
open Gauss


theorem price {ν : Type} [Finite ν] {m : L.I}
    (hw : 0 < C.W) (a : Arena R.F L.B) (w : ν → ℝ)
    (U : Pulse ν R.F (P.Assign (R.b m)) D)
    (h : ∀ d x, U.read a w d x = R.gauge d m * Q.x d m x) :
    (U.trial (R.hardware m)).price a (L.lab m).toPriceAt w =
    ((Q.output hw).burst m).cost (R.hardware m).env := by
  rw [U.price _ _ _ _ (fun d x => by rw [h]; exact Q.safe hw m d x)]
  rw [show U.read a w = (Q.output hw).tip m from funext fun d => funext (h d)]
  rfl

#print axioms price
end Rack.Outlet
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
