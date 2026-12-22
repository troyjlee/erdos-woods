import SpectralSampleAverage
import SpectralExtensionTotal
import OrdersSelectionError

/-!
# Averaged reserve deficit at each programmed candidate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

open Filtration (Column)
open Polar
variable {ι₀ γ : Type} [Fintype ι₀] [Fintype γ] {M₀ : ι₀ → ℕ}
  [DecidableEq γ] [DecidableEq ι₀] [LinearOrder (γ ⊕ Column M₀)]
namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool (γ ⊕ Column M₀) G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))

namespace Picked
open OrderedEquality
variable {P Y Z W p C}
    (a : P.Picked Y Z W p C) (b : Fin (G^2))
    (r₁ r₂ : γ ⊕ Column M₀ → α) (σ : Gal(K/ℚ)) (Y₁ : γ → Column M₀ → 𝓞 K)
    (t₀ : ι₀ → ℝ) (U₀ : ℝ)

theorem reserve_mean [Profiles] [Nonempty α] (hr : Function.Injective r₂) :
    (𝔼 i, let L := a.selection.main r₁ r₂ σ Y₁ t₀ U₀ b i
          let R := a.selection.reserve r₁ r₂ σ Y₁ t₀ U₀ b i
          extending R W (extension D G) (∑ o, quotientCost L (extension D G) o)) ≤
      reserve K α G l * P.I.mass * Fintype.card (slices p α) * S.batch G := by
  have hd := zero_lt_one.trans S.low.gt
  have : NeZero (extension D G) := ⟨(pow_pos hd _).ne'⟩
  refine le_trans (expect_le_expect ?_) (a.extend r₂ b hr)
  intro i _
  have he := C.extension_le p σ Y₁ t₀ U₀
    (C.batch p b P.V S.β P.method (P.sources penalty) r₁)
    (C.batch p b P.V S.β P.method (P.sources penalty) r₂)
    (P.timing Z) (depth G) (positions D G i) W (extension D G)
  simpa only [Fintype.card_fin] using! he

#print axioms reserve_mean

end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
