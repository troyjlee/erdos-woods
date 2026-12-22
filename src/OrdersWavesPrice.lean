import OrdersWavesVisible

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



variable (W₀ : System K)
  (hd : 0 ≤ d₀)
  (hx : ∀ j i, log (Set.range fun y => X.waves j y i).ncard ≤ w₀)
  (hz : ∀ j i, log (Set.range fun y => Z.waves j y i).ncard ≤ w₀)
  [Profiles]

include hd hx hz
omit [DecidableEq (γ ⊕ Column N)] [DecidableEq γ] [DecidableEq β] [DecidableEq α] in
theorem wave_cover {S₁ S₂ : Test K (X.env.prod Z.env)}
    (h : ∀ L : ScaledModel W₀.v₀ 0, S₁.read L ≤ (lamps).read L ⊔ S₂.read L) :
    W₀.C.cost S₁ ≤ W₀.C.cost S₂ + 2 * (I.mass * Fintype.card (slices p α × (γ ⊕ Column N)) *
      Fintype.card m * d₀ * w₀) := by
  refine W₀.C_transfer.cost_le_of_ub fun L => ?_
  rw [two_mul,map_add]
  have hX := (X.wave_cost L hd hx).comap (.of_forall fun _ => Env.local_fst (B:=Z.env))
  have hZ := (Z.wave_cost L hd hz).comap (.of_forall fun _ => Env.local_snd (A:=X.env))
  have hs := (hX.sup hZ).sup_right (S₂.read L)
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst),
    Read.comap_bot (.of_forall fun _ => Env.local_snd),bot_sup_eq,bot_sup_eq] at hs
  exact hs.mono (by simpa only [separate_read,Read.left,Read.right] using h L) le_rfl

#print axioms wave_cover
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
