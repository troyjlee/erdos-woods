import SpectralTrialChanges
import SpectralTranslateStackDet
import SpectralDoubleChange

/-!
# The direct price difference is the measured change in graph depths
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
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
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

open Polar
open ErdosWoods.Comparison.Orders.Metric
open Filtration (Column)
variable {ι₀ γ : Type} [Fintype ι₀] [Fintype γ] {M₀ : ι₀ → ℕ}
    [DecidableEq γ] [DecidableEq ι₀] [LinearOrder (γ ⊕ Column M₀)]
    (r₁ r₂ : γ ⊕ Column M₀ → α)
    (σ : Gal(K/ℚ)) (Y : γ → Column M₀ → 𝓞 K)
    (t₀ : ι₀ → ℝ) (U₀ z : ℝ) (ℓ : ℕ)
    (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (M₀ j)))
    (B₀ : Matrix (Column M₀) (Column M₀) (𝓞 K))
    [Profiles] (ht : t ≤ N)
    (ha : ∀ i : γ ⊕ Column M₀, 0 ≤ graphDepth M₀ U₀ t₀ i)

/- Use the same equality as the abstract face lemmas, including on the two graph blocks. -/
namespace OrderedEquality
scoped instance (priority := high) eqRows {γ β : Type} {Q : β → ℕ}
    [ord : LinearOrder (γ ⊕ Column Q)] : DecidableEq (γ ⊕ Column Q) :=
  ord.toDecidableEq
end OrderedEquality
open OrderedEquality

include ht ha
omit [Nonempty α] [Nonempty m] in
theorem lowering_eq (y : ι₀ → ℝ)
    (hy : ∀ i : γ ⊕ Column M₀, 0 ≤ graphDepth M₀ U₀ (fun i => t₀ i - y i) i) :
    let X := D.batch p b V β A₀ x r₁
    let Z' := D.batch p b V β A₀ x r₂
    let T := times V hh Z t N u
    let L := D.leftMachine p σ Y t₀ U₀ X Z' T z ℓ
    lowering L G y =
      D.changeAt p b V β A₀ x hh Z G r₁ t N u z ℓ (σ • stack Y 1)
        (graphDepth M₀ U₀ (fun i => t₀ i - y i)) -
      D.changeAt p b V β A₀ x hh Z G r₁ t N u z ℓ (σ • stack Y 1) (graphDepth M₀ U₀ t₀) := by
  intro X Z' T L
  have hm : (σ • stack Y 1).det ≠ 0 :=
    (translate_stack_det σ Y 1 Matrix.det_one).trans_ne one_ne_zero
  have h₁ := D.left_projects p σ Y t₀ U₀ X Z' T z ℓ G
  rw [D.outbound_change (ht:=ht) (hm:=hm) (ha:=hy),
    D.outbound_change (ht:=ht) (hm:=hm) (ha:=ha),sub_sub_sub_cancel_right]
  exact congrArg₂ (· - ·) (h₁.direct_cost y) h₁.start_cost

#print axioms lowering_eq

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
