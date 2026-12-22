import SpectralPacketPayment
import SpectralLeafFormula

/-!
# Sum the current price formula over realized and auxiliary rows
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

open Radicals.Active
variable {α : Type} [Fintype α] (W : α → ℝ) (h : α → R.shape.Leaf → ℝ)
    (ξ δ : ℝ)

def radii (a : α) (i : P.Packets) (l : R.shape.Leaf) :=
  radius (P.allocation R i l) l (W a) (h a l) ξ

def leafContact (i : P.plan.In) :=
  ∑ l, (frequencyProfile F S Q Y (R.leaf (P.packet i) l)).contact / R.shape.share l

def historyFee (i : P.plan.In) (a : α) :=
  ∑ l, remainder (R.leaf (P.packet i) l) l (h a l) ξ

def tolerance := (Fintype.card R.shape.Leaf:ℝ) * δ

variable (D H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

omit [Fintype α] in
theorem packet_price
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    (a : α) (i : P.plan.In) :
    totalFee (P.allocation R (.inl i)) (P.radii R W h ξ a (.inl i)) δ =
      W a * P.packetMass i + (P.bundle R D H N f frame).leaves i +
      P.leafContact R i + P.historyFee R h ξ i a + tolerance R δ := by
  simp only [totalFee,radii,fun l => fee_split Q Y _ l
    (P.allocation_small R (.inl i) l) hd (W a) (h a l) ξ,sum_add_distrib,
    ←mul_sum,P.allocation_mass,sum_const,card_univ,nsmul_eq_mul]
  rfl

omit [Fintype α] in
theorem empty_price (a : α) (i : P.ColumnsOf ⊕ P.ColumnsOf) :
    totalFee (P.allocation R (.inr i)) (P.radii R W h ξ a (.inr i)) δ = tolerance R δ := by
  simp [totalFee,allocation,empty_fee,tolerance]

#print axioms packet_price

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
