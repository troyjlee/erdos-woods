import OrdersWavesPrior
import OrdersSelection

/-! # Uniform shortfall on the nominal selected levels -/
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

omit [DecidableEq β] [DecidableEq γ] in
include P in
private theorem polynomial :
    (G:ℝ)^110 + 1 + 2 * (2 * depth G * (G:ℝ)^103) ≤ 2 * (G:ℝ)^110 := by
  have h₀ : 1 ≤ (G:ℝ)^109 := one_le_pow₀ P.one
  have h₁ := mul_le_mul_of_nonneg_right P.strong (by positivity : 0 ≤ (G:ℝ)^109)
  unfold depth
  linarith only [h₀,h₁]

variable [Profiles] [IsGalois ℚ K]

include a in
theorem selected_prior
    {u' : ℚ} {r₀ : Radicals u' K} {ι₀ : Type} [Fintype ι₀] {N₀ : ι₀ → ℕ}
    {J : ι₀ → Type} [∀ i, Fintype (J i)]
    {CB : Bench r₀ ((X₀).env.prod (Z₀).env) N₀ J}
    (Q : Rates (C.leftMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀) CB) (e : ℕ)
    (hg : ∀ j, graphDepth (γ:=γ) N u t₀ j ≤ H)
    (hFlags : ∀ v ∈ CB.small, (∀ j, flagDepth (γ:=γ) (Q.flags v) u t₀ j ≤ H) ∧
      ∃ M, ActsByBlocks M (Q.flags v))
    (hex : W.C.cost Q.fixed ≤ W.C.cost ((X₀).fixed T₀)) :
    let R₀ := Q.reserve (C.leftMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀)
      (C.rightMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀)
      (C.sumMachine p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀) e CB
    R₀.shortfall W.C ((X₀).total T₀ ℓ₀) ≤
      (∑ v ∈ CB.small ∪ CB.remote, v.place.weight * R₀.depth v) *
        (Selection.measure p (Fin (S.batch G)) P.I α *
          Fintype.card (γ ⊕ Column N) * (2 * (G:ℝ)^110)) := by
  intro R₀
  have h := C.prior_raw p σ U t₀ u X₀ Z₀ T₀ (depth G) ℓ₀ W
    (show 0 ≤ 2 * depth G by unfold depth; positivity)
    (a.wave r₁ b) (a.wave r₂ b) a.initial_top Q e a.hH hg hFlags hex (a.prior_full r₁ b i)
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (R₀.positive v).le))
  rw [Selection.measure,Fintype.card_prod,Nat.cast_mul,Fintype.card_fin]
  let x := (S.batch G:ℝ) * P.I.mass * Fintype.card (slices p α) * Fintype.card (γ ⊕ Column N)
  have hx : 0 ≤ x := by have := P.I.mass_pos;unfold x;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polynomial (P:=P)) hx)
  exact (by ring : _ = _).le

#print axioms selected_prior
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
