import SpectralRotated
import SpectralPlacement

/-!
# Place the translated packet using the inverse label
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

variable (σ : Gal(E/ℚ)) (D : ℝ)

variable {q G N₀ : ℕ} {δ : ℝ} (T : Palette q F.mesh (P.rotated R) δ) (p₀ : Fin N₀)

def atLabel (G : ℕ) : (Fin (G^2) × Board E F) ↪ T.Spot N₀ (G^2) × Gal(E/ℚ) where
  toFun x := ((p₀,Sum.inl (x.1,x.2.2)), σ*x.2.1⁻¹)
  inj' := by
    rintro ⟨b,g,i⟩ ⟨b',g',i'⟩
    simp
    grind

def translatedPlacement (G : ℕ) :
    Instructions.Placement T P.translated G p₀ (P.mainLetter σ) P.fullOrder lengths where
  address := Prod.snd
  place := P.atLabel R σ T p₀ G
  spot := fun _ _ => rfl
  length := fun _ _ => rfl
  orders := by
    intro b l i
    rw [P.rotated_order R]
    change P.fullOrder l i = P.fullOrder ((σ*l.1⁻¹)⁻¹*σ,l.2) i
    simp [mul_assoc]

#print axioms translatedPlacement

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
