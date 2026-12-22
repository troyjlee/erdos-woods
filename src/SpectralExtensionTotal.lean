import SpectralOperandCapacity
import SelectedArchiveTrial

/-!
# The total reserved capacity is the extension length of the chosen batch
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


variable [Nonempty α] (e : ℕ) [NeZero e]

omit [DecidableEq β] [DecidableEq γ] [Profiles] in
theorem added_eq :
    (∑ i, quotientCost (D.leftMachine p σ Y t₀ u X Z T z ℓ) e i) =
    I.mass * Fintype.card (slices p α × (γ ⊕ Column N)) * Fintype.card m *
      finrank ℚ K * (T.prefixDepth - 𝔼 a, D.initial p z a) * log e := by
  change (∑ i : slices p α × m, I.mass * (T.prefixDepth - D.initial p z i.1) *
      log (Nat.card (Jet.Operands K γ (Column N) e))) = _
  rw [operands_log, depth_average (m:=m)]
  ring

theorem extension_le :
    let L := D.leftMachine p σ Y t₀ u X Z T z ℓ
    let R := D.rightMachine p σ Y t₀ u X Z T z ℓ
    let W' := D.runMatrix p (1 : Matrix (γ ⊕ Column N) _ (𝓞 K))
    let y := D.runDepth p z (0 : (γ ⊕ Column N) → ℝ)
    extending R W₀ e (∑ i, quotientCost L e i) ≤
      I.mass * Fintype.card (slices p α × (γ ⊕ Column N)) * Fintype.card m *
      finrank ℚ K * (T.prefixDepth - 𝔼 a, D.initial p z a) * log e -
      (W₀.C.cost (Z.assayAt T (ℓ*e) W' y) - W₀.C.cost (Z.assayAt T ℓ W' y)) := by
  intro L R W' y
  rw [extending,show ∀ a b c : ℝ, a+b-c = a-(c-b) by intros;ring]
  exact sub_le_sub (D.added_eq p σ Y t₀ u X Z T z ℓ e).le
    (D.reserve_charge p σ Y t₀ u X Z T z ℓ W₀ e)

#print axioms extension_le

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
