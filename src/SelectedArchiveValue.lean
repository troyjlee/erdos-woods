import SelectedArchiveProposal
import SpectralTrialWeight

/-! # Normalizing the two credits in a funded trial -/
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


attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells

variable [Profiles] {e : ℕ}
  (d₀ : Funded (D.leftMachine p σ Y t₀ u X Z T z ℓ) (D.rightMachine p σ Y t₀ u X Z T z ℓ) (D.sumMachine p σ Y t₀ u X Z T z ℓ) e C (D.proposal p σ Y t₀ u X Z T z ℓ C flags depth credit gain
    hpos hle hstart hact))
  {factor : ℝ} (hf : 0 ≤ factor)

omit [DecidableEq β] [DecidableEq γ]
theorem earned_eq :
    Trial.paid (d₀.run (X.total T ℓ) factor hf) =
      I.mass * Fintype.card m * ∑ v ∈ C.small ∪ C.remote, v.place.weight * credit v := by
  change (∑ v ∈ C.small ∪ C.remote, v.place.weight *
    (depth v * X.total T ℓ - (depth v * X.total T ℓ - I.mass * Fintype.card m * credit v))) = _
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem benefit_eq :
    (d₀.run (X.total T ℓ) factor hf).reserve.common =
      Selection.measure p m I α * ∑ v ∈ C.small, v.place.weight * gain v := by
  change (∑ v ∈ C.small, v.place.weight *
    (I.mass * Fintype.card m * Fintype.card (slices p α) * gain v)) = _
  rw [Selection.measure,mul_sum]
  exact sum_congr rfl fun v _ => by ring

#print axioms earned_eq
#print axioms benefit_eq
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
