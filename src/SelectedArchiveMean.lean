import SelectedArchiveReturn
import SpectralTrialWeight

/-! # Rebate accounting under the trial weights -/
set_option maxHeartbeats 1900000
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
    {ι : Type} [Fintype ι] [Nonempty ι] [NeZero c]
    (ℓs : ι → ℕ) (T : Gal(E/ℚ) × Fin c × ι → Trial E)
    {cost : ℝ} (wt : ∀ j, (T j).factor = Trial.weight Gal(E/ℚ) (Fin c) ι cost)

include wt in
theorem avg_paid [Nonempty P.Alphabet]
    (pr : ∀ p ∈ S, Nat.Prime p)
    (hn : ∀ j, 0 < ℓs j) (sub : ∀ j, (ℓs j).primeFactors ⊆ S)
    (h₀ : 0 ≤ θ) (hθ : θ ≤ 1)
    (hd : ∀ b, Disjoint (points E S) (distant i b V₀ hh Λ))
    (hp : ∀ b, Liquid i b V₀ hh Λ hm θ)
    (he : ∀ σ b j, Trial.paid (T (σ,b,j)) / cost =
      D.award i b V₀ β₀ hh Λ (P.fullAllocation R) σ S Q Y hm (ℓs j) /
        (Fintype.card (slices i P.Alphabet):ℝ)) :
    (1-θ) * P.history R (D.elapsed i V₀ β₀) + (𝔼 j, log (ℓs j)) * P.inputMass ≤
      Trial.avg univ T Trial.paid := by

  rw [Trial.uniform T wt,expect_comm]
  refine le_trans (le_of_eq (expect_const univ_nonempty _).symm) (expect_le_expect ?_)
  intro b _
  rw [expect_comm,expect_mul,←expect_const (univ_nonempty (α:=ι)) ((1-θ) * _),←expect_add_distrib]
  refine expect_le_expect fun j _ => ?_
  have : NeZero (ℓs j) := ⟨(hn j).ne'⟩
  simp_rw [he]
  exact le_trans (P.award_history R D i V₀ β₀ (ℓs j) h₀)
    (P.award_mean R D i b V₀ β₀ hh Λ (ℓs j) hm (hd b) pr (sub j) hθ (hp b))

attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
include wt in
omit [IsGalois ℚ E] in
theorem avg_overlap (amount : ℝ)
    (he : ∀ j, (T j).reserve.common / cost = amount) :
    Trial.avg univ T (fun t => t.reserve.common) = amount := by
  rw [Trial.uniform T wt]
  simp only [he,expect_const univ_nonempty]

#print axioms avg_paid
#print axioms avg_overlap
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
