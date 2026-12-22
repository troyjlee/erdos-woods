import SpectralPoleBound

/-!
# The net scalar charge after sorting a pair
-/

set_option autoImplicit false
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

open Null


def net (f : Board E F → ℕ) :=
  (frequencyProfile F S Q Y f).energy (localDifferent E S) - Cost.form (frequencyCost F) f

theorem net_sorted {x z : Board E F → ℕ} {D H N : ℕ} (o : Null.Outer F D H N)
    (hl : A.domain.hi ≤ H) (h : (V.extension r F).Twin x z) :
    net F S Q Y (fun i => min (x i) (z i)) + net F S Q Y (fun i => max (x i) (z i)) ≤
      net F S Q Y x + net F S Q Y z + 2 * (cushion E D H * d^2) := by
  have ht (q : Board E F → ℕ) : net F S Q Y q =
      localDifferent E S / 2 * (frequencyProfile F S Q Y q).square +
        (frequencyProfile F S Q Y q).product - (frequencyProfile F S Q Y q).contact := by
    unfold net
    simp only [Profile.energy,frequencyProfile]
    ring
  change net F S Q Y (floorPair F x z) + net F S Q Y (ceilPair F x z) ≤ _
  simp only [ht]
  obtain ⟨ha,hb⟩ := twin_poles F o hl h
  have hs := congrArg (fun a => localDifferent E S / 2 * a) (square_sort F S Q Y x z)
  linarith only [ha,hb,hs,finite_sort F S Q Y x z,product_sort F S Q Y x z]

#print axioms net_sorted
end Settings
end ErdosWoods.Comparison.Orders.Radicals
