import SpectralProjectedBatch

/-!
# Pure and mixed test prices on the concrete packet batches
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


variable (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
    (B₀ : Matrix (Column N) (Column N) (𝓞 K))

theorem price_direct (y : β → ℝ) :
    let M₀ := D.leftMachine p σ Y t₀ u X Z T z ℓ
    W₀.C.cost (M₀.T + M₀.Y.direct (fun i => y i.2)) =
      W₀.C.cost (outbound (D.signal_typed p X.typed) (σ • stack Y 1)
        (D.prime p X T z ℓ) (D.initial p z) (graphDepth N u (fun i => t₀ i - y i))) :=
  (D.left_projects p σ Y t₀ u X Z T z ℓ W₀).direct_cost y

omit [Profiles] in
theorem price_mixed (hB : ActsByBlocks B₀ F₀) :
    let M₀ := D.leftMachine p σ Y t₀ u X Z T z ℓ
    let M₁ := D.rightMachine p σ Y t₀ u X Z T z ℓ
    let M₂ := D.sumMachine p σ Y t₀ u X Z T z ℓ
    W₀.C.cost (interleaved M₀ M₁ M₂ (M₂.Y.localTest (fun i => F₀ i.2)) + priorTest M₀) =
      W₀.C.cost (mixedTest (D.signal_typed p X.typed) (D.signal_typed p Z.typed)
        (σ • stack Y B₀) (D.prime p X T z ℓ) (D.prime p Z T z ℓ)
        (D.initial p z) (flagDepth F₀ u t₀)) := by
  exact Projects.mixed_cost ℓ T.prefixDepth (D.left_projects p σ Y t₀ u X Z T z ℓ W₀)
    (D.right_projects p σ Y t₀ u X Z T z ℓ W₀)
    0 0 (by simp [Test.Taps]) (by simp [Test.Pure]) F₀ B₀ hB

#print axioms price_direct
#print axioms price_mixed

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
