import OrdersOldCurrent
import OrdersOldSupp
import SpectralSampleMachines

/-! # A uniform joint price for the principal and reserve markers -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option synthInstance.maxSize 4096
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



local notation "X₀" => D.batch i b₁ V₀ β₀ A₀ x (P.mainLetter σ)
local notation "X₁" => D.batch i b₁ V₀ β₀ A₀ x (P.reserveLetter σ)
local notation "M₀" => D.leftMachine i σ Z₀.Y t₀ u₂ X₀ X₁ (times V₀ hh Λ t₁ N₁ u₁) z ℓ
local notation "M₁" => D.rightMachine i σ Z₀.Y t₀ u₂ X₀ X₁ (times V₀ hh Λ t₁ N₁ u₁) z ℓ

open Polar Cascade

variable (d' h' n' : ℕ) (f' : ℕ → ℝ) (frame : ℝ)
    {δ' : ℝ} (acc : P.Accuracy R δ')
    {Sys : WindowPrice.System E} (hs : LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)

local notation "MASS" => Selection.measure i m₀ I P.Alphabet
local notation "FEE" => D.extras i b₁ V₀ β₀ A₀ x (P.mainLetter σ) hh Λ t₁ (P.reserveLetter σ)
local notation "ROW" => P.markRows R D i b₁ V₀ β₀ A₀ x σ

include hs hd acc
theorem active_payment [Nonempty m₀] [Nonempty P.Alphabet]
    (W : slices i P.Alphabet → ℝ)
    (h : slices i P.Alphabet → R.shape.Leaf → ℝ)
    (lp : ∀ a i l, acc.high ≤ P.radii R W h acc.ξ a i l)
    (up : ∀ a i l, ε * P.radii R W h acc.ξ a i l ≤ acc.high⁻¹)
    (hp : ∀ a i l, Active.Energy l (ROW a i) (P.radii R W h acc.ξ a i l))
    {d₁ : ℝ} (hc : FEE ≤ MASS * d₁) (e' : ℕ) :
    ∃ fee, Allowance Sys (exp (Λ.cand i b₁)) (M₀).T fee ∧
      fee + exp (Λ.cand i b₁) * (supplemented M₁ e').fee ≤
        MASS * (P.principalPrice R W h d' h' n' f' frame + δ' + d₁) := by
  have ha := P.marker_bound R M₀ ROW (exp_pos (Λ.cand i b₁)) hh W h d' h' n' f' frame
    acc hs hd (P.main_old R D i b₁ V₀ β₀ A₀ x hh Λ σ Z₀ t₀ t₁ N₁ u₁ u₂ z ℓ) lp up hp
  refine ⟨_,ha,?_⟩
  rw [supplemented_fee,P.reserve_old R D i b₁ V₀ β₀ A₀ x hh Λ σ Z₀ t₀ t₁ N₁ u₁ u₂ z ℓ]
  rw [Instructions.extras] at hc
  have hz : (M₀).cut.J.mass = I.mass := rfl
  rw [hz,add_assoc,←mul_add,mul_comm I.mass,Selection.measure,mul_add _ _ d₁]
  exact add_le_add le_rfl hc

#print axioms active_payment
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
