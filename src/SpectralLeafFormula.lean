import SpectralDiscriminant
import SpectralMarkerList

/-!
# Exact splitting of the joint marker price on a binary leaf
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration
open scoped Classical BigOperators Topology
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {S : Finset ℕ}
variable [IsGalois ℚ E]
  (Q : ∀ v : FinPlace E, Jets.Prism v.resPrime E)
  {cuts : FinPlace E → Finset ℝ}
  (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))
  {L : Tree.Shape} (u : Board E F → ℕ) (l : L.Leaf)
namespace Active

def radius (W h ξ : ℝ) := L.share l * W +
  (h + boardLength F (Function.curry u)) / Fintype.card Gal(E/ℚ) + Width.sphereTerm E + ξ

def remainder (h ξ : ℝ) :=
  boardMass F (Function.curry u) * (h / Fintype.card Gal(E/ℚ) + ξ) / L.share l

omit [IsGalois ℚ E] in
theorem square_eq (hu : ∀ x, u x ≤ 1) :
    boardSquare F (Function.curry u) = boardMass F (Function.curry u) := by
  refine sum_congr rfl fun g _ => sum_congr rfl fun I _ => ?_
  rcases (by have := hu (g,I); omega : u (g,I) = 0 ∨ u (g,I) = 1) with h|h <;>
    simp [Function.curry_apply,h]

theorem fee_split (hu : ∀ x, u x ≤ 1)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    (W h ξ : ℝ) :
    fee u l (radius u l W h ξ) =
      W * boardMass F (Function.curry u) +
      (frequencyProfile F S Q Y u).energy (localDifferent E S) / L.share l +
      (frequencyProfile F S Q Y u).contact / L.share l +
      remainder u l h ξ := by
  have hs : L.share l ≠ 0 := by unfold Tree.Shape.share; positivity
  rw [fee,radius,Profile.energy,remainder]
  simp only [frequencyProfile,square_eq u hu,Width.sphereTerm,←hd]
  field_simp
  ring

theorem empty_fee (W : ℝ) :
    fee (E:=E) (F:=F) (fun _ => 0) l W = 0 := by
  simp [fee,Cost.form,boardMass,Layout.average]

#print axioms fee_split
end Active

end ErdosWoods.Comparison.Orders.Radicals
