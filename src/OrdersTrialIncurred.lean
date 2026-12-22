import OrdersTrialPrior
import SelectedArchiveTrial
import OrdersSelection

/-! # Prior shortfall for a funded trial at the exact displayed frequencies -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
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

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))


open Discount Polar
open Filtration (Column)
namespace Picked
variable {P Z W p C}
  {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] {N : β → ℕ}
  {Y : Auxiliary.Pool (γ ⊕ Column N) G}
  (a : P.Picked Y Z W p C) (r₁ r₂ : γ ⊕ Column N → α)
  (σ : Gal(K/ℚ)) (U : γ → Column N → 𝓞 K)
  (t₀ : β → ℝ) (u : ℝ) (b : Fin (G^2)) (i : Fin (G^40))

local notation "X₀" => C.batch p b P.V S.β P.method (P.sources penalty) r₁
local notation "Z₀" => C.batch p b P.V S.β P.method (P.sources penalty) r₂
local notation "T₀" => P.timing Z
local notation "ℓ₀" => positions D G i

variable [Profiles] [IsGalois ℚ K]

include a in
theorem prior_incurred
    {u' : ℚ} {r₀ : Radicals u' K} {ι₀ : Type} [Fintype ι₀] {N₀ : ι₀ → ℕ}
    {J : ι₀ → Type} [∀ i, Fintype (J i)]
    {CB : Bench r₀ ((X₀).env.prod (Z₀).env) N₀ J}
    (Q : Rates (C.leftMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀) CB) (e : ℕ)
    (hg : ∀ j, graphDepth (γ:=γ) N u t₀ j ≤ H)
    (hFlags : ∀ v ∈ CB.small, (∀ j, flagDepth (γ:=γ) (Q.flags v) u t₀ j ≤ H) ∧
      ∃ M, ActsByBlocks M (Q.flags v))
    (hfixed : Q.fixed = ((X₀).fixed T₀).pull (Env.local_fst (B:=(Z₀).env)))
    (hd : Q.depth = priorDepth s CB.small CB.remote G)
    (h : Funded (C.leftMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀)
      (C.rightMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀)
      (C.sumMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀) e CB Q)
    (factor : ℝ) (hf : 0 ≤ factor) :
    (h.run ((X₀).total T₀ ℓ₀) factor hf).incurred s W.C CB.small CB.remote G
      (Fintype.card (γ ⊕ Column N)) (Selection.measure p (Fin (S.batch G)) P.I α) := by
  have hex : W.C.cost Q.fixed ≤ W.C.cost ((X₀).fixed T₀) := by
    rw [hfixed,W.C_transfer.cost_fst]
  have hs := a.selected_prior r₁ r₂ σ U t₀ u b i Q e hg hFlags hex
  unfold Trial.incurred
  rw [←hd]
  exact hs

#print axioms prior_incurred
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
