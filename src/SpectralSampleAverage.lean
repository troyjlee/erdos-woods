import SpectralSampleMachines

/-!
# From trial costs to the observed prices on the whole selected sample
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

variable {n G h : ℕ} {a : Fin n} {pick : Fin n → Fin (G^2)}
    {row : Fin n → α} {d : Fin (G^2)}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n (G^2))
    (h : ℕ) (p : Fin n) (b : Fin (G^2)) (F : Face M A P symbol penalty H B)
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
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)


open Polar
open ErdosWoods.Comparison.Orders.Metric
open Filtration (Column)
open OrderedEquality
variable {V} {C : Config V symbol penalty H B n (G^2)}
    {ι₀ γ : Type} [Fintype ι₀] [Fintype γ] {M₀ : ι₀ → ℕ}
    [DecidableEq γ] [DecidableEq ι₀] [LinearOrder (γ ⊕ Column M₀)]
    {Y₀ : Auxiliary.Pool (γ ⊕ Column M₀) G}

namespace Selection
variable {p β A₀ x hh Z Sys moduli}
    (D' : Selection p β A₀ x hh Z Sys moduli C Y₀)
    (r₁ r₂ : γ ⊕ Column M₀ → α)
    (σ : Gal(K/ℚ)) (Y : γ → Column M₀ → 𝓞 K)
    (t₀ : ι₀ → ℝ) (U₀ : ℝ)
    (F₀ : ∀ j, Discount.Flag K (Symmetric.Rows (M₀ j)))
    (B₀ : Matrix (Column M₀) (Column M₀) (𝓞 K))
    [Profiles] (ha : ∀ i : γ ⊕ Column M₀, 0 ≤ graphDepth M₀ U₀ t₀ i)

include ha
omit [Nonempty m] in
theorem mean_lowering (y : ι₀ → ℝ)
    (hy : ∀ i : γ ⊕ Column M₀, 0 ≤ graphDepth M₀ U₀ (fun i => t₀ i - y i) i) :
    (𝔼 b, 𝔼 i, lowering (D'.main r₁ r₂ σ Y t₀ U₀ b i) Sys y / measure p m I α) =
      D'.observed r₁ (σ • stack Y 1) (graphDepth M₀ U₀ (fun i => t₀ i - y i)) -
      D'.observed r₁ (σ • stack Y 1) (graphDepth M₀ U₀ t₀) := by
  simp only [observed_eq,←expect_sub_distrib]
  refine expect_congr rfl fun b _ => expect_congr rfl fun i _ => ?_
  unfold readAt
  rw [←sub_div]
  exact congrArg (· / measure p m I α) (C.lowering_eq p b V β A₀ x hh Z Sys r₁ r₂ σ Y t₀ U₀ D'.z (moduli i)
    D'.ordered ha y hy (u:=D'.u))

omit [Nonempty m] in
theorem mean_combining (hB : ActsByBlocks B₀ F₀) (hm : B₀.det = 1)
    (hy : ∀ i : γ ⊕ Column M₀, 0 ≤ flagDepth F₀ U₀ t₀ i) :
    (𝔼 b, 𝔼 i, combining (D'.main r₁ r₂ σ Y t₀ U₀ b i) (D'.reserve r₁ r₂ σ Y t₀ U₀ b i)
      (D'.combined r₁ r₂ σ Y t₀ U₀ b i) Sys F₀ / measure p m I α) =
      D'.observed (Sum.elim r₁ r₂) (Mixed.extend (σ • stack Y B₀))
        (Mixed.depth (flagDepth F₀ U₀ t₀)) -
      D'.observed r₁ (σ • stack Y 1) (graphDepth M₀ U₀ t₀) := by
  simp only [observed_eq,←expect_sub_distrib]
  refine expect_congr rfl fun b _ => expect_congr rfl fun i _ => ?_
  unfold readAt
  rw [←sub_div]
  exact congrArg (· / measure p m I α) (C.combining_eq p b V β A₀ x hh Z Sys r₁ r₂ σ Y t₀ U₀ D'.z (moduli i)
    F₀ B₀ D'.ordered ha hB hm hy (u:=D'.u))

#print axioms mean_lowering
#print axioms mean_combining

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
