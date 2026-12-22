import SpectralRotated
import SelectedArchiveTransmit

/-! # The prescribed marker pattern on the full translated alphabet -/

set_option maxHeartbeats 850000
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
def fullAllocation : P.Full → R.shape.Leaf → Board E F → ℕ :=
  Sum.elim (P.allocation R) (fun _ _ _ => 0)

theorem full_small (i : P.Full) (l : R.shape.Leaf) (x : Board E F) :
    P.fullAllocation R i l x ≤ 1 := by
  cases i with
  | inl i => exact P.allocation_small R i l x
  | inr i => exact Nat.zero_le _

theorem full_allocated (i : P.Full) (x : Board E F) :
    ∑ l, P.fullAllocation R i l x = P.fullOrder x i := by
  cases i with
  | inl i => exact P.allocated R x i
  | inr i => simp [fullAllocation, fullOrder,Lift.padding]

theorem shows (σ : Gal(E/ℚ)) :
    Instructions.Shows (P.fullAllocation R) σ (P.mainLetter σ) (P.rotated R) P.translated := by
  intro i l g
  rw [P.rotated_main]
  cases i with
  | inl i =>
    ext I
    rw [P.marked_iff,mul_inv_rev,inv_inv]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
  | inr i =>
    simp [letter,P.blank,Active.target,fullAllocation]

#print axioms shows
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
