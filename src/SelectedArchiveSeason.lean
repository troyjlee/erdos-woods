import SelectedArchiveCount

/-! # The same pair of prime-market bounds works for every sweep size -/
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open NumberField Filter Finset Real Radicals Selected
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Tiling Tiling.Palette Tiling.Palette.Instructions

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ) {w : Size}
  (F : Discount.Layout w) (s : Shape)

structure Market where
  L : ℝ
  C : ℝ
  M : ℝ
  nonneg : 0 ≤ C
  beyond : ∀ v : FinPlace K, L ≤ (v.resPrime.val:ℝ) →
    v.abv (discr K) = 1 ∧ v ∉ points K S
  limit : ∀ D : Band, M ≤ D.lo →
      (∑ p ∈ remote (Active.fence s F) D, log p.val / p.val) ≤ (D.len+1)*C

theorem market (hpnt : PrimeEstimate.Result) :
    Nonempty (Market K S F s) := by
  obtain ⟨L,hL⟩ := exclusive (K:=K) S
  obtain ⟨C,hC,M,hM⟩ := remote_bound hpnt (Active.fence s F)
  exact ⟨L,C,M,hC.le,hL,hM⟩

variable {K S F s}
open scoped Classical

theorem Market.offer [IsGalois ℚ K]
    (B : Market K S F s) (hpnt : PrimeEstimate.Result)
    {k q n c : ℕ} {A : Pattern K s k F.Piece} {δ : ℝ}
    (V : Palette q F.mesh A δ) {ε θ U : ℝ} (hh : 0 ≤ ε) (ht : 0 < θ) :
    ∃ m' : ℕ, ∃ hm : 0 < m', ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
      ∀ i b, Instructions.Available i b V hh Z B.L B.C θ hm :=
  liquid_late V hh hpnt ht B.nonneg B.limit

#print axioms market
#print axioms Market.offer
end ErdosWoods.Comparison.Orders.Tree.Archive
