import OrdersWavesBound

/-! # A common reading for the pure post and the mixed post -/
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

theorem basal_visible (h₀ : ∀ a, D.initial p z a ≤ d₀) :
    (basal M₀).read L ≤ (lamps).read L := by
  rw [leftMachine,projectedMachine,basal_read]
  refine (posted _).mpr fun a j i => Polar.visible_anti ?_ (D.lamp_left p X Z L a j i)
  simpa using h₀ a

theorem blank_visible (h₀ : ∀ a, D.initial p z a ≤ d₀)
    (h₁ : ∀ a i, D.initial p z a + graphDepth (γ:=γ) N u t₀ i ≤ d₀) :
    (blanket M₀).read L ≤ (lamps).read L := by
  rw [blanket,Test.read_add]
  refine sup_le (D.basal_visible p σ Y t₀ u X Z T z ℓ L h₀) ?_
  rw [leftMachine,projectedMachine,machine_direct,
    rotated_posts (fun a j i => (D.signal_typed p X.typed a j i).comp Env.local_fst)]
  exact (posted _).mpr fun a j i => Polar.visible_anti (h₁ a i)
    (rows_all (fun k => D.lamp_left p X Z L a j k) _ i)


variable (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
    (B₀ : Matrix (Column N) (Column N) (𝓞 K))

theorem combined_visible (h₀ : ∀ a, D.initial p z a ≤ d₀) (hB : ActsByBlocks B₀ F₀)
    (h₁ : ∀ a i, D.initial p z a + flagDepth (γ:=γ) F₀ u t₀ i ≤ d₀) :
    (combinedTest M₀ M₁ M₂ F₀).read L ≤ (lamps).read L ⊔ (revenue M₁).read L := by
  rw [combinedTest,interleaved,Test.read_add,Test.read_add]
  refine sup_le (sup_le_sup (D.basal_visible p σ Y t₀ u X Z T z ℓ L h₀) le_rfl)
    (le_sup_of_le_left ?_)
  rw [incrementTest,sumMachine,machine_local _ _ _ _ _ _ _ _ _ _ _ _ hB,
    rotated_posts (both_typed (D.signal_typed p X.typed) (D.signal_typed p Z.typed))]
  exact (posted _).mpr fun a j i => Polar.visible_anti (h₁ a i)
    (rows_all (fun k => D.lamp_sum p X Z L a j k) _ i)

#print axioms combined_visible
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
