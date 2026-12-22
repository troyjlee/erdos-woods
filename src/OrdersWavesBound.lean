import OrdersWavesRead

/-! # All candidate readings are determined by a single simultaneous request -/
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


omit [DecidableEq γ] [DecidableEq β] in
theorem context_read (a : slices p α) (j : m) (i : γ ⊕ Column N) :
    D.signal p X.waves a j i ∈ Polar.visible (𝓞 K) ((X.listenAll d₀).read L) d₀ := by
  rw [D.signal_sum p]
  exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (X.wave_visible L j (b,i)))

omit [DecidableEq γ] [DecidableEq β] in
theorem lamp_left (a : slices p α) (j : m) (i : γ ⊕ Column N) :
    fromLeft Z.Space (D.signal p X.waves a j) i ∈ Polar.visible (𝓞 K)
      ((separate (X.listenAll d₀) (Z.listenAll d₀)).read L) d₀ := by
  rw [separate_read]
  exact visible_left le_sup_left (D.context_read p X L a j i)

omit [DecidableEq γ] [DecidableEq β] in
theorem lamp_sum (a : slices p α) (j : m) (i : γ ⊕ Column N) :
    (fromLeft Z.Space (D.signal p X.waves a j) + fromRight X.Space (D.signal p Z.waves a j)) i ∈
      Polar.visible (𝓞 K) ((separate (X.listenAll d₀) (Z.listenAll d₀)).read L) d₀ := by
  rw [Pi.add_apply]
  refine Submodule.add_mem _ (D.lamp_left p X Z L a j i) ?_
  rw [separate_read]
  exact visible_right le_sup_right (D.context_read p Z L a j i)

#print axioms context_read
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
