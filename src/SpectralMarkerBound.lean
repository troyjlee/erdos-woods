import SpectralGeneralRule
import SpectralMeanMarkers

/-!
# Joint archimedean payment for the marked part of the filtered experiment

The remaining tests are priced separately. The accuracy and the lower bound
on log size are chosen before any dimensions or copy counts of the signals.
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

open Cone WindowPrice Cascade
open ErdosWoods.Comparison.Orders.Tree (Direction Raw Circuit Pitch)
variable {α b₀ J X : Type} [Fintype α] [Fintype b₀] [Fintype J]
  {A₀ : Env X} {η κ ε T : ℝ}
variable (M : Machine E A₀ J P.Packets P.Dimensions)
  {q : Direction η R.shape M.cut.J}
  (z : α → P.Packets → Raw E b₀ A₀ q)
  (hk : 0 < κ) (he : 0 ≤ ε)

variable [Fintype X] [Nonempty b₀] {δ : ℝ}
  [Nonempty α] [Nonempty X]
  (W : α → ℝ) (h : α → R.shape.Leaf → ℝ) (D H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

structure Accuracy (δ : ℝ) where
  ξ : ℝ
  pos : 0 < ξ
  high : ℝ
  large : 1 ≤ high
  price : P.penalty R ξ ≤ δ
  uniform : ∀ {J : Type} (e : ℝ) (Z : J → P.Packets → R.shape.Leaf → ℝ),
      0 ≤ e → (∀ j i l, high ≤ Z j i l) → (∀ j i l, e * Z j i l ≤ high⁻¹) →
        P.Calibrated R Z e ξ

theorem accuracy (hd : 0 < δ) : Nonempty (P.Accuracy R δ) := by
  obtain ⟨ξ,hξ,hp⟩ := P.small_penalty R hd
  obtain ⟨H,hH,hf⟩ := P.uniform R hξ
  exact ⟨⟨ξ,hξ,H,hH,hp,hf⟩⟩

theorem marker_bound (acc : P.Accuracy R δ) {system : WindowPrice.System E}
    (hs : LiteralRule system) {extra : Test E A₀}
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    (hold : M.old = P.current R M z hk he T + extra)
    (hl : ∀ a i l, acc.high ≤ P.radii R W h acc.ξ a i l)
    (hu : ∀ a i l, ε * P.radii R W h acc.ξ a i l ≤ acc.high⁻¹)
    (hp : P.Within R M z (P.radii R W h acc.ξ)) :
    Allowance system κ M.T
      (M.cut.J.mass * Fintype.card b₀ * Fintype.card α *
        (P.principalPrice R W h D H N f frame + δ) + κ * extra.fee) := by
  have price := P.current_allowance R M z hk he _ hs.extend hold (acc.uniform ε _ he hl hu) hp
  rw [P.normalized R W h acc.ξ D H N f frame hd,←mul_assoc] at price
  exact price.mono (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl acc.price) (by have := M.cut.J.mass_pos; positivity)) le_rfl)

#print axioms marker_bound

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
