import SpectralRescaled

/-!
# The integrated price of the determinant correction

The rescaled determinant contributes the negative packet products,
the graph scale and the frame overhead. Inactive rows have zero mass.
-/

set_option autoImplicit false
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

variable {b : P.plan.In → ℝ} (R : P.Rigged b)

theorem scalar_lower (i : P.plan.In) :
    (R.H - log (operatorBound E s n K m) - 1) + b i ≤ archScalar (R.scalar i:E) := by
  let a := (R.H - log (operatorBound E s n K m) - 1) + b i
  calc
    _ = ∑ w : InfinitePlace E, (Place.inf w).weight * a := by
      rw [← sum_mul,Place.sum_weight_inf,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Place.inf w).weight_pos.le
      have h := (abs_le.mp (R.widths w.embedding i)).1
      rw [InfinitePlace.norm_embedding_eq] at h
      unfold a
      linarith only [h]

def packetMass (i : P.plan.In) := boardMass F (fun g I => P.plan.input (g,I) i)
def packetLog (i : P.plan.In) :=
  boardLength F (fun g I => P.plan.input (g,I) i) / (Fintype.card Gal(E/ℚ):ℝ)

def archCharge (H : ℕ) :=
  totalOn F fun x => archScalar (Jet.multiple (P.augmented R x) H)

theorem archCharge_eq (h : ∀ x i, P.plan.input x i ≤ H)
    (hm : ∀ x i, (V.schedule r F).list m m x i ≤ H) :
    P.archCharge R H = V.boardDet r F -
      ∑ i, P.packetMass i * archScalar (R.scalar i:E) := by
  rw [archCharge,boardDet]
  simp_rw [fun x => P.volume_arch R x (h x) (hm x)]
  simp only [totalOn,Layout.average,sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  simp only [packetMass,boardMass,Layout.average,sum_mul]
  rw [sum_comm (γ:=P.plan.In)]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm (γ:=P.plan.In)]
  refine sum_congr rfl fun I _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

theorem archCharge_le (h : ∀ x i, P.plan.input x i ≤ H)
    (hm : ∀ x i, (V.schedule r F).list m m x i ≤ H) :
    P.archCharge R H + R.H * P.inputMass + (∑ i, P.packetMass i * b i) ≤
    V.boardDet r F + (log (operatorBound E s n K m) + 1) * P.inputMass := by
  have ht : (R.H - log (operatorBound E s n K m) - 1) * P.inputMass +
      (∑ i, P.packetMass i * b i) ≤ ∑ i, P.packetMass i * archScalar (R.scalar i:E) := by
    rw [show P.inputMass = ∑ i, P.packetMass i from rfl,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm _ (P.packetMass i),←mul_add]
    exact mul_le_mul_of_nonneg_left (P.scalar_lower R i) (mass_nonneg _)
  rw [P.archCharge_eq R h hm]
  linarith only [ht]

#print axioms archCharge_le
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
