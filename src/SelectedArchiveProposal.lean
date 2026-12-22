import SelectedArchivePair
import SelectedArchiveTrial

/-! # A trial budget expressed in terms of the original, unmixed instructions -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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


open ErdosWoods.Comparison.Orders.Metric
variable [DecidableEq β] [DecidableEq γ]
  {r : ℚ} {r₀ : Radicals r K} {ψ : Type} [Fintype ψ] {D' : ψ → ℕ}
  {J : ψ → Type} [∀ j, Fintype (J j)]
  (C : Bench r₀ (X.env.prod Z.env) D' J)
  (flags : FinPlace K → (j : β) → Discount.Flag K (Symmetric.Rows (N j)))
  (depth credit gain : FinPlace K → ℝ)
  (hpos : ∀ v, 0 < depth v) (hle : ∀ v, depth v ≤ 1)
variable (hstart : C.start = ((D.leftMachine p σ Y t₀ u X Z T z ℓ)).T + ((D.leftMachine p σ Y t₀ u X Z T z ℓ)).Y.direct 0)
  (hact : ∀ v, C.flagged v = inspect (D.leftMachine p σ Y t₀ u X Z T z ℓ) (flags v))
omit [DecidableEq β] [DecidableEq γ] [DecidableEq α] [DecidableEq (γ ⊕ Column N)] [Fintype U] [Nonempty U] in
theorem background : ((X.fixed T).pull hf).Taps := by
  have h₀ := X.fixed_taps T
  generalize X.fixed T = U₁ at *
  induction U₁ using Test.induct2 <;> simp_all [Test.Taps]

def proposal : Rates (D.leftMachine p σ Y t₀ u X Z T z ℓ) C where
  fixed := (X.fixed T).pull Env.local_fst
  fixed_taps := background p X T Env.local_fst
  flags := flags
  depth := depth
  cap v := depth v * X.total T ℓ - I.mass * Fintype.card m * credit v
  gain := gain
  pos := hpos
  le := hle
  start := hstart
  act := hact

omit [DecidableEq β] [DecidableEq γ] in
theorem scaled_start [Profiles] (L : ScaledModel v κ) (a : ℝ) :
    L.testPrice.cost ((priorTest (D.leftMachine p σ Y t₀ u X Z T z ℓ)).scale a) = L.testPrice.cost ((X.prior T ℓ).scale a) := by
  have h₁ := D.scaled_prior p (fun a k i => (D.signal_typed p X.typed a k i).comp
    (Env.local_fst (B:=Z.env))) σ Y (D.initial p z) t₀ u (fixed_pull p X T ℓ Env.local_fst)
    (marker_pull p X T Env.local_fst) X Env.local_fst (fun _ _ _ _ => rfl) T ℓ
    (components p X T ℓ Env.local_fst) L a
  rw [←L.testPrice_at.cost_fst (E:=Z.env) ((X.prior T ℓ).scale a)]
  reduce_test_cost L
  exact congrArg Read.cost h₁


theorem funded [Profiles] (e : ℕ)
    (hp : ∀ v ∈ C.small ∪ C.remote, ∀ L : ScaledModel v C.κ,
      L.testPrice.cost ((X.prior T ℓ).scale (depth v)) ≤
        depth v * X.total T ℓ - I.mass * Fintype.card m * credit v +
          L.testPrice.cost ((X.fixed T).scale (depth v)))
    (hc : ∀ v ∈ C.small, ∃ B, ActsByBlocks B (flags v) ∧
      ∀ L : ScaledModel v C.κ, ∀ a, discount (D.leftMachine p σ Y t₀ u X Z T z ℓ) (D.rightMachine p σ Y t₀ u X Z T z ℓ) (D.sumMachine p σ Y t₀ u X Z T z ℓ) (flags v) L e (gain v) a) :
    Funded (D.leftMachine p σ Y t₀ u X Z T z ℓ) (D.rightMachine p σ Y t₀ u X Z T z ℓ) (D.sumMachine p σ Y t₀ u X Z T z ℓ) e C (D.proposal p σ Y t₀ u X Z T z ℓ C flags depth credit gain
      hpos hle hstart hact) := by
  refine ⟨fun v hv L => ?_,fun _ _ L => D.trial_paired p σ Y t₀ u X Z T z ℓ L,hc⟩
  change L.testPrice.cost ((priorTest (D.leftMachine p σ Y t₀ u X Z T z ℓ)).scale (depth v)) ≤
    depth v * X.total T ℓ - I.mass * Fintype.card m * credit v +
    L.testPrice.cost (((X.fixed T).pull Env.local_fst).scale (depth v))
  rw [D.scaled_start p σ Y t₀ u X Z T z ℓ L,←Test.pull_scale,L.testPrice_at.cost_fst]
  exact hp v hv L

#print axioms funded
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
