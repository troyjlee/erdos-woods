import SelectedArchivePadded

/-! # Simultaneous credit for a fixed candidate and prefix length -/
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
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
    {m₀ : Type} [Fintype m₀] [Nonempty m₀]
    (A₀ : Method β₀ m₀ R.shape) (x : (Fin n₀ → P.Alphabet) → Source E m₀ dir)
    {ε U g : ℝ} (hh : 0 ≤ ε)
    (Λ : V₀.Display n₀ c U g)
    (σ : Gal(E/ℚ)) {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
    (t₀ : Index P.plan.process.grade → ℝ) (t₁ N₁ u₁ u₂ z : ℝ) (ℓ : ℕ)

open scoped BigOperators
variable {m' : ℕ} (hm : 0 < m') {θ : ℝ}

theorem award_hours :
    (∑ j, D.hours i V₀ β₀ (P.fullAllocation R) j) =
      ∑ a, ∑ k, P.historyFee R (D.elapsed i V₀ β₀) 0 k a := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => P.full_history R (D.elapsed i V₀ β₀ j)

def awardTarget (θ : ℝ) :=
  ((∑ j, P.leafContact R j) + log ℓ * P.inputMass) +
    (1-θ) * (𝔼 a, ∑ j, P.historyFee R (D.elapsed i V₀ β₀) 0 j a)

theorem award_mean [Nonempty P.Alphabet] (hd : Disjoint (points E S) (distant i b₁ V₀ hh Λ))
    (pr : ∀ p ∈ S, Nat.Prime p) [NeZero ℓ] (sub : ℓ.primeFactors ⊆ S)
    (hθ : θ ≤ 1) (hp : Liquid i b₁ V₀ hh Λ hm θ) :
    P.awardTarget R D i V₀ β₀ ℓ θ ≤
      𝔼 σ : Gal(E/ℚ), D.award i b₁ V₀ β₀ hh Λ (P.fullAllocation R) σ S Q Y hm ℓ /
        (Fintype.card (slices i P.Alphabet):ℝ) := by
  have h := D.award_sum i b₁ V₀ β₀ hh Λ (P.fullAllocation R) S Q Y hm hd pr sub hθ hp (P.full_small R)

  rw [P.full_prefix,P.award_hours] at h
  have hN : 0 < (Fintype.card (slices i P.Alphabet):ℝ) := by positivity
  have hK : 0 < (Fintype.card Gal(E/ℚ):ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card,←sum_div,le_div_iff₀ hK,le_div_iff₀ hN]
  refine le_trans (le_of_eq ?_) h
  rw [awardTarget,Fintype.expect_eq_sum_div_card]
  field_simp

#print axioms award_mean
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
