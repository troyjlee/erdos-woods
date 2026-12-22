import SpectralProjectedBatch

/-!
# Charge the reserve extension to the ordinary change in the prefix exponent
-/

set_option autoImplicit false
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

variable (W₀ : System K)
    [DecidableEq γ] [DecidableEq β]

open ErdosWoods.Comparison.Orders.Metric
variable [Profiles]


theorem reserve_charge (e : ℕ) :
    let U₁ := D.rightMachine p σ Y t₀ u X Z T z ℓ
    let Q := basal U₁ + priorTest U₁
    let W' := D.runMatrix p (1 : Matrix (γ ⊕ Column N) _ (𝓞 K))
    let y := D.runDepth p z (0 : (γ ⊕ Column N) → ℝ)
    W₀.C.cost (Z.assayAt T (ℓ*e) W' y) - W₀.C.cost (Z.assayAt T ℓ W' y) ≤
      W₀.C.cost (Q + tuple U₁ (ℓ*e) T.prefixDepth) - W₀.C.cost Q := by
  intro U₁ Q W' y
  have hZ := D.right_projects p σ Y t₀ u X Z T z ℓ W₀
  have he : W₀.C.cost Q = W₀.C.cost (D.prime p Z T z ℓ) := hZ.reserve_cost
  rw [D.prime_eq p Z T] at he
  refine sub_le_sub ?_ he.le
  have hj : W₀.C.cost ((D.prime p Z T z (ℓ*e)).pull (Env.local_snd (A:=X.env))) =
      W₀.C.cost (Z.assayAt T (ℓ*e) W' y) := by
    rw [W₀.C_transfer.cost_snd,D.prime_eq]
  rw [←hj]
  exact W₀.C_transfer.cost_le (D.projected_extension p σ Y t₀ u Z T z ℓ Env.local_snd e)

#print axioms reserve_charge

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
