import OrdersWavesScale

/-! # The prior estimate for the actual trial schedule -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {M : Mesh ι} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m]

open Polar
open Filtration (Column)
variable {R χ : Type} [Fintype R] [DecidableEq R] {κ : ℝ} {v : FinPlace K}
   {L : ScaledModel v κ} {W : World L.series} {cut : Cut}

variable {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
    [DecidableEq (γ ⊕ Column N)]
    (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)
    (t₀ : β → ℝ) (u : ℝ)
    (X Z : PacketBatch K m dir χ (slices p α × (γ ⊕ Column N)))
    (T : PanelTime K s χ) (z : ℝ) (ℓ : ℕ)
    {U : Type} [Fintype U] [Nonempty U] {E : Env U}
    {f : U → X.Space} (hf : E.Local X.env f)


variable [DecidableEq γ] [DecidableEq β] {d₀ w₀ : ℝ}
  (L : ScaledModel v κ)


local notation "lamps" => separate (X.listenAll d₀) (Z.listenAll d₀)



variable (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
    (B₀ : Matrix (Column N) (Column N) (𝓞 K))



variable (W₀ : System K)
  (hd : 0 ≤ d₀)
  (hx : ∀ j i, log (Set.range fun y => X.waves j y i).ncard ≤ w₀)
  (hz : ∀ j i, log (Set.range fun y => Z.waves j y i).ncard ≤ w₀)
  (h₀ : ∀ a, D.initial p z a + H ≤ d₀) [Profiles]

variable {u' : ℚ} {r₀ : Radicals u' K} {ι₀ : Type} [Fintype ι₀] {N₀ : ι₀ → ℕ}
    {J : ι₀ → Type} [∀ i, Fintype (J i)]
    {CB : Bench r₀ (X.env.prod Z.env) N₀ J}
    (Q : Rates (D.leftMachine p σ Y t₀ u X Z T z ℓ) CB) (e : ℕ)
    (hH : 0 ≤ H) (hg : ∀ i, graphDepth (γ:=γ) N u t₀ i ≤ H)
    (hFlags : ∀ v ∈ CB.small, (∀ i, flagDepth (γ:=γ) (Q.flags v) u t₀ i ≤ H) ∧
      ∃ B, ActsByBlocks B (Q.flags v))
    (hex : W₀.C.cost Q.fixed ≤ W₀.C.cost (X.fixed T))
include hd hx hz h₀ hH hg hFlags hex
local notation "res0" => (Q.reserve (D.leftMachine p σ Y t₀ u X Z T z ℓ) (D.rightMachine p σ Y t₀ u X Z T z ℓ) (D.sumMachine p σ Y t₀ u X Z T z ℓ) e CB)

theorem prior_raw {E₀ : ℝ} (hp : X.total T ℓ + W₀.C.cost (X.fixed T) -
      W₀.C.cost (X.prior T ℓ) ≤ E₀) :
    (res0).shortfall W₀.C (X.total T ℓ) ≤
      (∑ v ∈ CB.small ∪ CB.remote, v.place.weight * (res0).depth v) *
        (E₀ + 2 * (I.mass * Fintype.card (slices p α × (γ ⊕ Column N)) *
          Fintype.card m * d₀ * w₀)) := by
  rw [Bench.Reserve.shortfall,sum_mul]
  have hb : ∀ a, D.initial p z a ≤ d₀ := fun a =>
    (le_add_of_nonneg_right hH).trans (h₀ a)
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg v.place.weight_pos.le ((res0).positive v).le)
  have he : W₀.C.cost (res0).fixed ≤ W₀.C.cost (X.fixed T) := hex
  rw [Bench.Reserve.baseTap]
  by_cases hs : v ∈ CB.small
  · obtain ⟨h,B,hB⟩ := hFlags v hs
    rw [ite_eq_left hs]
    have hs' := D.combined_post p σ Y t₀ u X Z T z ℓ (Q.flags v) B W₀ hd hx hz hb hB
      (fun a i => (add_le_add le_rfl (h i)).trans (h₀ a))
    simp only [Rates.reserve] at he ⊢
    linarith only [hp,he,hs']
  · rw [ite_eq_right hs]
    have hs' := D.blanket_post p σ Y t₀ u X Z T z ℓ W₀ hd hx hz hb
      (fun a i => (add_le_add le_rfl (hg i)).trans (h₀ a))
    simp only [Rates.reserve] at he ⊢
    linarith only [hp,he,hs']

#print axioms prior_raw
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
