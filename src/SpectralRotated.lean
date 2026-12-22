import SpectralActualWeights

/-!
# Transport the current letters by every field automorphism

The initial symbols are unmarked. A marked symbol records both a packet and a
translation of its automorphism labels.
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

abbrev Alphabet := Gal(E/ℚ) × ((P.Full ⊕ P.Full) ⊕ P.Full)

def auxLetter (g : Gal(E/ℚ)) (i : P.Full) : P.Alphabet := (g,.inl (.inl i))
def mainLetter (g : Gal(E/ℚ)) (i : P.Full) : P.Alphabet := (g,.inl (.inr i))
def reserveLetter (g : Gal(E/ℚ)) (i : P.Full) : P.Alphabet := (g,.inr i)

abbrev paletteSize := Fintype.card (Gal(E/ℚ) × P.Packets)

def translated : P.Alphabet → Fin (P.paletteSize+1)
  | (g,.inl (.inr (.inl i))) => (Fintype.equivFin (Gal(E/ℚ) × P.Packets) (g,i)).succ
  | _ => 0

def reserveFee (D : ℝ) : P.Alphabet → ℝ := fun x => Sum.elim (fun _ => 0) (fun _ => D) x.2

def rotated : Pattern E R.shape P.paletteSize F.Piece :=
  fun l g => Fin.cases ∅ fun i =>
    let w := (Fintype.equivFin (Gal(E/ℚ) × P.Packets)).symm i
    P.scheme R l (w.1⁻¹ * g) (P.letter (.inl w.2))

theorem rotated_zero (l : R.shape.Leaf) (g : Gal(E/ℚ)) : P.rotated R l g 0 = ∅ := rfl

theorem rotated_main (σ : Gal(E/ℚ)) (l : R.shape.Leaf) (g : Gal(E/ℚ)) (i : P.Full) :
    P.rotated R l g (P.translated (P.mainLetter σ i)) =
      P.scheme R l (σ⁻¹ * g) (P.letter i) := by
  cases i with
  | inl i => simp [rotated,translated,mainLetter]
  | inr i => rfl

theorem rotated_order (σ : Gal(E/ℚ)) (I : F.Piece) (g : Gal(E/ℚ)) (i : P.Full) :
    multiplicity (P.rotated R) (P.translated ∘ P.mainLetter σ) I g i =
      P.fullOrder (g⁻¹ * σ,I) i := by
  rw [←show (σ⁻¹ * g)⁻¹ = g⁻¹ * σ by simp,←P.marked R]
  unfold Palette.multiplicity
  congr 1
  ext l
  simp [markedLeaves,rotated_main]

#print axioms rotated_order

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
