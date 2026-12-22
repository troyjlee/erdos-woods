import SpectralPairNet
import SelectedNullProfile
import SpectralEnvelope
import OrdersBinary

/-!
# A single binary shape for all translated inputs

The assignment of leaves may depend on the input, but the exact dyadic
shares and the number and indexing of leaves do not.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

structure Split (V : Settings A t m K d Z C) (r : Radicals q.value E) (F : Layout s)
    (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))
    (budget residue : ℝ) where
  shape : Tree.Shape
  leaf : (Board E F → ℕ) → shape.Leaf → Board E F → ℕ
  small : ∀ a, (V.extension r F).Offered a ∨ (V.extension r F).Residual a → ∀ l x, leaf a l x ≤ 1
  sum : ∀ a, (V.extension r F).Offered a ∨ (V.extension r F).Residual a → ∀ x, ∑ l, leaf a l x = a x
  dispersion : ∀ a, (V.extension r F).Offered a →
    (∑ l, (frequencyProfile F S Q Y (leaf a l)).energy (localDifferent E S) / shape.share l) -
      (frequencyProfile F S Q Y a).energy (localDifferent E S) ≤
      budget + (V.extension r F).charge a * budget
  paired : ∀ x z, (V.extension r F).Twin x z →
    (∑ l, (frequencyProfile F S Q Y (leaf z l)).energy (localDifferent E S) / shape.share l) -
      net F S Q Y z + net F S Q Y (fun i => min (x i) (z i)) +
        net F S Q Y (fun i => max (x i) (z i)) ≤ residue - Cost.form (frequencyCost F) x

#print axioms Split
end Settings
end ErdosWoods.Comparison.Orders.Radicals
