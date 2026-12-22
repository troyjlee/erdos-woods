import SpectralMarkerSupply
import SpectralBundle
import SpectralArchCharge

/-!
# Assign binary leaves to actual packets and zero leaves to the auxiliary rows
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
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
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
variable (P : V.Presentation r F (frequencyCost F) n p)
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

def allocation (i : P.Packets) : R.shape.Leaf → Board E F → ℕ :=
  Sum.elim (fun j => R.leaf (P.packet j)) (fun _ _ _ => 0) i

theorem allocation_small (i : P.Packets) (l : R.shape.Leaf) (x : Board E F) :
    P.allocation R i l x ≤ 1 := by
  cases i with
  | inl i => exact R.small _ (P.cost.all_inputs i) l x
  | inr i => exact Nat.zero_le _

theorem allocated (x : Board E F) (i : P.Packets) :
    ∑ l, P.allocation R i l x = P.loadAt x i := by
  cases i with
  | inl i => exact R.sum _ (P.cost.all_inputs i) x
  | inr i => simp [allocation,loadAt,padded]

theorem allocation_mass (i : P.Packets) :
    (∑ l, boardMass F (Function.curry (P.allocation R i l))) =
      boardMass F (fun g I => P.loadAt (g,I) i) := by
  simp only [boardMass,Layout.average,Function.curry_apply]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by rw [←sum_mul,←Nat.cast_sum,P.allocated]

theorem allocation_length (i : P.Packets) :
    (∑ l, boardLength F (Function.curry (P.allocation R i l))) =
      boardLength F (fun g I => P.loadAt (g,I) i) := by
  simp only [boardLength,Layout.logarithmic,Function.curry_apply]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by rw [←sum_mul,←Nat.cast_sum,P.allocated]

#print axioms allocated
#print axioms allocation_mass

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
