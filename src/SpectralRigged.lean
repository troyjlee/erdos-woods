import SpectralDual
import SpectralEnlarge
import SpectralRealization
import OrdersFieldLift

/-!
# One integral realization and one denominator at every board position
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable {c : Board E F → Board E F → ℝ}
  (P : V.Presentation r F c n p)

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

abbrev Rigged (b : P.plan.In → ℝ) :=
  Metric.Realization P.matrix P.target b (operatorBound E s n K m)

theorem rigged (b : P.plan.In → ℝ) : Nonempty (P.Rigged b) :=
  Metric.realize P.matrix P.target b (zero_lt_one.trans_le (operator_one ..))
    P.target_conj P.target_det P.target_frame

def stencils (x : Board E F) (i : Index P.plan.process.grade) : Pairing (𝓞 E) :=
  Option.elim (Index.forget P.plan.process.grade i)
    (Relative.constants (r.sheetRows F (r.cellLabel F x.1 x.2)) x.1) (fun _ => 1)

theorem stencils_map (x : Board E F) (i : Index P.plan.process.grade) :
    (P.stencils x i).map (algebraMap (𝓞 E) E) = P.patterns x i := by
  change Option P.plan.Out at i
  cases i with
  | none => exact (P.main_pair x).symm
  | some l => exact Matrix.map_one (n:=Fin 2) (algebraMap (𝓞 E) E) (map_zero _) (map_one _)

abbrev Packets := Metric.Augment P.plan.In P.ColumnsOf
def loadAt (x : Board E F) : P.Packets → ℕ := padded (P.plan.input x)

variable {b : P.plan.In → ℝ} (R : P.Rigged b)

def overField (i : P.Packets) (k : P.ColumnsOf) : E := R.Y i k

theorem nonzero_scalar (i : P.plan.In) : (R.scalar i:E) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.mpr (R.ne i)

def adjusted (x : Board E F) :
    Lift (P.overField R) (P.loadAt x) (P.vector x) (P.patterns x) 1 :=
  (P.lifts x).enlarge (P.nonzero_scalar R) R.rows

def augmented (x : Board E F) :
    Lift (P.overField R) (P.loadAt x) (P.vector x)
      (fun i => (P.stencils x i).map (algebraMap (𝓞 E) E)) 1 where
  nonzero := one_ne_zero
  U := (P.adjusted R x).U
  later := (P.adjusted R x).later
  leading i k h l := by rw [P.stencils_map x]; exact (P.adjusted R x).leading i k h l
  layer := (P.adjusted R x).layer

theorem clear_all :
    ∃ z : 𝓞 E, z ≠ 0 ∧ ∀ x, Nonempty ((P.augmented R x).Integral 1 z R.Y) := by
  refine Lift.integral_family (P.augmented R) one_ne_zero (fun i k => ?_)
  rw [map_one,one_mul]
  rfl

#print axioms rigged
#print axioms clear_all
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
