import OrdersWavesPrice
import SelectedArchivePair
import SelectedArchiveShort

/-! # The measured cost of the common raw reading over any retained reserve -/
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



variable (W₀ : System K) [Profiles]

omit [DecidableEq γ] [DecidableEq β] in
theorem prime_lower :
    W₀.C.cost (X.prior T ℓ) ≤ W₀.C.cost (D.prime p X T z ℓ) :=
  W₀.C_transfer.cost_mono (show X.prior T ℓ ≤ _ + _ from le_self_add)

theorem blanket_lower :
    W₀.C.cost (X.prior T ℓ) ≤ W₀.C.cost (blanket M₀ + priorTest M₀) := by
  have he : W₀.C.cost (revenue M₀) = W₀.C.cost (D.prime p X T z ℓ) :=
    (W₀.C_transfer.cost_congr (D.priced_revenue p σ Y t₀ u X T z ℓ Env.local_fst)).trans
      (W₀.C_transfer.cost_fst _)
  refine (D.prime_lower p X T z ℓ W₀).trans (he.ge.trans (W₀.C_transfer.cost_mono ?_))
  exact add_le_add le_self_add le_rfl

theorem combined_lower :
    W₀.C.cost (X.prior T ℓ) + W₀.C.cost (revenue M₁) ≤
      W₀.C.cost (combinedTest M₀ M₁ M₂ F₀ + priorTest M₀) := by
  have he : W₀.C.cost (revenue M₁) = W₀.C.cost (D.prime p Z T z ℓ) :=
    (W₀.C_transfer.cost_congr (D.priced_revenue p σ Y t₀ u Z T z ℓ Env.local_snd)).trans
      (W₀.C_transfer.cost_snd _)
  rw [he,combinedTest,interleaved_add]
  refine (add_le_add (D.prime_lower p X T z ℓ W₀) le_rfl).trans ?_
  rw [← W₀.C_transfer.cost_prod]
  refine le_trans ?_ (W₀.C_transfer.cost_mono le_self_add)
  refine (W₀.C_transfer.cost_congr ?_).le
  intro L
  rw [Test.read_add,Test.read_add]
  exact congrArg₂ (· ⊔ ·)
    (D.priced_revenue p σ Y t₀ u X T z ℓ Env.local_fst L).symm
    (D.priced_revenue p σ Y t₀ u Z T z ℓ Env.local_snd L).symm

#print axioms blanket_lower
#print axioms combined_lower
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
