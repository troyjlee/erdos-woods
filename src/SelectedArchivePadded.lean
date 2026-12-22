import SelectedArchivePrize
import SelectedArchivePattern
import SpectralMeanMarkers

/-! # Prefix savings ignore the auxiliary padding coordinates -/
set_option maxHeartbeats 1400000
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



open Tree.Tiling Tree.Tiling.Palette

theorem full_contact :
    ∑ i, ∑ l, finitePair F S Q Y (Function.curry (P.fullAllocation R i l)) / R.shape.share l =
      ∑ i, P.leafContact R i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz : ∀ v : FinPlace E, ∀ u, enumerate v F (Function.curry (fun _ => 0)) u = [] := by
    intro v u
    simp [enumerate]
  have hw : finitePair F S Q Y (Function.curry (fun _ => 0)) = 0 := by
    simp [finitePair,Haar.Division.estimate,hz]
  simp only [fullAllocation,Sum.elim_inl,Sum.elim_inr,allocation,hw,zero_div,sum_const_zero,add_zero]
  rfl

theorem full_mass :
    ∑ i, boardMass F (Function.curry fun w => ∑ l, P.fullAllocation R i l w) = P.inputMass := by
  simp only [P.full_allocated]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [fullOrder,Lift.padding,loadAt,padded,boardMass,Layout.average,inputMass]

theorem full_prefix (ℓ : ℕ) :
    Instructions.prefixPart (P.fullAllocation R) S Q Y ℓ =
      (∑ i, P.leafContact R i) + log ℓ * P.inputMass := by
  rw [Instructions.prefixPart,sum_add_distrib,←mul_sum,P.full_contact,P.full_mass]

theorem full_history (h : R.shape.Leaf → ℝ) :
    ∑ i, ∑ l, Active.remainder (P.fullAllocation R i l) l (h l) 0 =
      ∑ i, ∑ l, Active.remainder (R.leaf (P.packet i) l) l (h l) 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz : ∀ l : R.shape.Leaf, Active.remainder (fun _ : Board E F => 0) l (h l) 0 = 0 := by
    intro l
    simp [Active.remainder,boardMass,Layout.average]
  simp only [fullAllocation,Sum.elim_inl,Sum.elim_inr,allocation,hz,sum_const_zero,add_zero]

#print axioms full_prefix
#print axioms full_history
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
