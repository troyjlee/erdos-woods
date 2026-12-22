import SelectedArchiveStorehouse

/-! # Concrete delivery to both the outer flag and the inner reserve -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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


open Tree.Tiling Tree.Tiling.Palette Tree.Tiling.Palette.Instructions
open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice
open Tree.Schedule Sweep Sweep.Bands
variable {p₀ : Nat.Primes} {D' B e : ℝ} {n₀ c : ℕ}
    (D : Instructions F.mesh (P.rotated R) p₀ P.translated (P.reserveFee D') e B n₀ c)
    (i : Fin n₀) (b₁ : Fin c)
    {q : ℕ} {δ : ℝ} (V₀ : Palette q F.mesh (P.rotated R) δ)
    {d₀ : Type} [Fintype d₀] (β₀ : Module.Basis d₀ ℤ (𝓞 E))
    {η : ℝ} {I : Sector} {dir : Direction η R.shape I}
    {m₀ : Type} [Fintype m₀]
    (A₀ : Method β₀ m₀ R.shape) (x : (Fin n₀ → P.Alphabet) → Source E m₀ dir)
    {ε U g : ℝ} (hh : 0 ≤ ε)
    (Λ : V₀.Display n₀ c U g)
    (σ : Gal(E/ℚ)) {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
    (t₀ : Index P.plan.process.grade → ℝ) (t₁ N₁ u₁ u₂ z : ℝ) (ℓ : ℕ)

set_option synthInstance.maxSize 4096 in
theorem actual_stock (hp : Pitch η) (hη : 2*R.shape.height*η ≤ ε)
    (hpref : 0 ≤ u₁) (ht : 3^R.shape.height * u₁ ≤ t₁) :
    P.stocked Z₀
      (D.leftMachine i σ Z₀.Y t₀ u₂
        (D.batch i b₁ V₀ β₀ A₀ x (P.mainLetter σ))
        (D.batch i b₁ V₀ β₀ A₀ x (P.reserveLetter σ))
        (times V₀ hh Λ t₁ N₁ u₁) z ℓ)
      (exp_pos (Λ.cand i b₁)) := by
  intro cell j l o ho
  apply D.coordinate
  intro j₀
  exact D.hand_over i b₁ V₀ β₀ A₀ x (P.mainLetter σ) hh Λ (P.fullAllocation R)
    σ t₁ (P.shows R σ) hp hη hpref ht N₁ u₁ ℓ (j₀,.inl l)
    (P.full_small R _) cell (ho.trans_eq (P.allocated R cell l).symm) j.2

#print axioms actual_stock
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
