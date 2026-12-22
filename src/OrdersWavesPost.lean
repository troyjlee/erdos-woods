import OrdersWavesLower

/-! # The additional cost of the pure and mixed taps in the prior estimate -/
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


local notation "M₀" => D.leftMachine p σ Y t₀ u X Z T z ℓ
local notation "M₁" => D.rightMachine p σ Y t₀ u X Z T z ℓ
local notation "M₂" => D.sumMachine p σ Y t₀ u X Z T z ℓ
local notation "lamps" => separate (X.listenAll d₀) (Z.listenAll d₀)



variable (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
    (B₀ : Matrix (Column N) (Column N) (𝓞 K))



variable (W₀ : System K)
  (hd : 0 ≤ d₀)
  (hx : ∀ j i, log (Set.range fun y => X.waves j y i).ncard ≤ w₀)
  (hz : ∀ j i, log (Set.range fun y => Z.waves j y i).ncard ≤ w₀)
  (h₀ : ∀ a, D.initial p z a ≤ d₀) [Profiles]

include hd hx hz h₀
local notation "charge" => 2 * (I.mass * Fintype.card (slices p α × (γ ⊕ Column N)) *
  Fintype.card m * d₀ * w₀)

theorem blanket_post (h₁ : ∀ a i, D.initial p z a + graphDepth (γ:=γ) N u t₀ i ≤ d₀) :
    W₀.C.cost (blanket M₀) - W₀.C.cost (blanket M₀ + priorTest M₀) ≤
      charge - W₀.C.cost (X.prior T ℓ) := by
  have h₂ := wave_cover p X Z W₀ hd hx hz (S₂:=0)
    (fun L => le_sup_of_le_left (D.blank_visible p σ Y t₀ u X Z T z ℓ L h₀ h₁))
  rw [W₀.C_transfer.cost_zero,zero_add] at h₂
  exact sub_le_sub h₂ (D.blanket_lower p σ Y t₀ u X Z T z ℓ W₀)

theorem combined_post (hB : ActsByBlocks B₀ F₀)
    (h₁ : ∀ a i, D.initial p z a + flagDepth (γ:=γ) F₀ u t₀ i ≤ d₀) :
    W₀.C.cost (combinedTest M₀ M₁ M₂ F₀) -
      W₀.C.cost (combinedTest M₀ M₁ M₂ F₀ + priorTest M₀) ≤
      charge - W₀.C.cost (X.prior T ℓ) := by
  have h₂ := wave_cover p X Z W₀ hd hx hz
    (fun L => D.combined_visible p σ Y t₀ u X Z T z ℓ L F₀ B₀ h₀ hB h₁)
  refine (sub_le_sub h₂ (D.combined_lower p σ Y t₀ u X Z T z ℓ F₀ W₀)).trans_eq ?_
  abel

#print axioms combined_post
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
