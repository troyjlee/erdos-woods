import SelectedCascadeFold
import SelectedCascadeInverse
import OAI.NumberTheory.Beal.WindowProtocol.Transmit
import OAI.NumberTheory.Beal.Sensor.Formula
import OAI.NumberTheory.Beal.Bose.Gauss

/-!
# Full-sector sensors embedded in a multiplexed window protocol
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)

def pick (i : D) (t : P.Term i) : P.Term i :=
  if act i then (t.1,none) else t

def build (e : K →+* F) (T b : ℝ) :=
  Beam.Fold.rig (P.rig e 1 T true b) (pick P act)

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem score (T : ℝ) (i : D) (t : P.Term i) :
    P.score 1 T 0 0 i (pick P act i t) = P.score 1 T 0 0 i t := by
  unfold Mux.score pick
  split <;> simp

omit [NumberField K] [Finite X] [Nonempty X] in
theorem typed (e : K →+* F) (T b : ℝ) :
    (build P act e T b).Typed P.sector :=
  Beam.Fold.typed _ _ (P.rig_typed e 1 T true b)

scoped instance assignment (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _

def edge (e : K →+* F) (T b : ℝ) :
    Beam.Wire (P.score 1 T 0 0) (build P act e T b) :=
  Beam.Links.wire (N:=N) (F:=fun i => Option (P.Piece i)) act _ _

variable [Degree.PenaltyTheory]

theorem payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, PowerPrice.Payable Z (fun n => build P act e T n)
      (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v hs P.sector (fun n => typed P act e T n)
    (fun _ => Mux.height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (Mux.height_pos one_pos hT).ne'

end Carriers
end ErdosWoods.Comparison.Orders.Cascade
