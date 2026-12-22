import OrdersOldUniform
import SelectedArchiveDeliver
import SpectralMarkerBound

/-! # Identify the rotated active markers in the concrete machine -/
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

def markRows (a : slices i P.Alphabet) (j : P.Packets) :=
  (D.signals i b₁ V₀ β₀ A₀ x (P.mainLetter σ) (E:=(X₀).env.prod (X₁).env)
    Env.local_fst (a,.inl j)).rotate σ

theorem main_old :
    (M₀).old =
      P.current R M₀ (P.markRows R D i b₁ V₀ β₀ A₀ x σ) (exp_pos (Λ.cand i b₁)) hh t₁ +
        D.archiveExtra i b₁ V₀ β₀ A₀ x (P.mainLetter σ) hh Λ t₁ (P.reserveLetter σ) := by
  refine (D.old_split i b₁ V₀ β₀ A₀ x (P.mainLetter σ) hh Λ (P.fullAllocation R) σ t₁
    (E:=(X₀).env.prod (X₁).env) Env.local_fst (P.shows R σ)).trans ?_
  apply congrArg (· + _)
  rw [Fintype.sum_prod_type]
  unfold Presentation.current
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sum_type]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  exact sum_eq_zero fun i _ => by
    rw [Raw.solo,marks]
    exact sum_eq_zero fun j _ => by cases (show (0:ℕ) = 1 from j.2.property)

theorem reserve_old :
    (M₁).old =
      D.archiveReserve i b₁ V₀ β₀ A₀ x (P.mainLetter σ) hh Λ t₁ (P.reserveLetter σ) :=
  D.old_empty i b₁ V₀ β₀ A₀ x (P.reserveLetter σ) hh Λ t₁
    (E:=(X₀).env.prod (X₁).env) Env.local_snd (fun _ => P.rotated_zero R)

#print axioms main_old
#print axioms reserve_old
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
