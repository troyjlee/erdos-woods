import SpectralSelectionMesh
import SpectralAllocation
import SpectralGraphAssign
import OrdersFace

/-!
# The selected symbols enumerate precisely the supplied graph orders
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

open Tree.Tiling Tree.Tiling.Palette

abbrev colors := Fintype.card P.Packets

def letter (i : P.Full) : Fin (P.colors+1) :=
  Sum.elim (fun r => (Fintype.equivFin P.Packets r).succ) (fun _ => 0) i

def scheme : Pattern E R.shape P.colors F.Piece :=
  fun l g => Fin.cases ∅ fun i =>
    univ.filter fun I => P.allocation R ((Fintype.equivFin P.Packets).symm i) l (g⁻¹,I) = 1

theorem blank (g : Gal(E/ℚ)) (l : R.shape.Leaf) : P.scheme R l g 0 = ∅ := rfl

theorem marked_iff (g : Gal(E/ℚ)) (l : R.shape.Leaf) (i : P.Packets) (I : F.Piece) :
    I ∈ P.scheme R l g (P.letter (.inl i)) ↔ P.allocation R i l (g⁻¹,I) = 1 := by
  simp [scheme,letter]

theorem marked (I : F.Piece) (g : Gal(E/ℚ)) (i : P.Full) :
    multiplicity (P.scheme R) P.letter I g i = P.fullOrder (g⁻¹,I) i := by
  rcases i with i|i
  · have he : markedLeaves (P.scheme R) (P.letter (.inl i)) g I =
        Active.leaves (P.allocation R i) (g⁻¹,I) := by
      ext l
      simp only [markedLeaves,Active.leaves,mem_filter,P.marked_iff]
    rw [Palette.multiplicity,he,Active.card_leaves _ (P.allocation_small R i),P.allocated]
    rfl
  · change (univ.filter (fun l => I ∈ P.scheme R l g 0)).card = 0
    simp [blank]

theorem serves (I : F.Piece) (g : Gal(E/ℚ)) (i : P.Full) :
    P.fullOrder (g,I) i ≤ Fintype.card R.shape.Leaf := by
  rw [←inv_inv g,←P.marked R]
  exact card_le_univ _

#print axioms marked

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
