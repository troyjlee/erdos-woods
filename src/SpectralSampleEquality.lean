import SpectralSampleAverage

/-!
# The sampled machines are independent of the row equality decision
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

variable {V} {C : Config V symbol penalty H B n (G^2)}
    {ι₀ γ : Type} [Fintype ι₀] [Fintype γ] {M₀ : ι₀ → ℕ}
    [LinearOrder (γ ⊕ Column M₀)]
    {Y₀ : Auxiliary.Pool (γ ⊕ Column M₀) G}

namespace Selection
variable {p β A₀ x hh Z Sys moduli}
    (D' : Selection p β A₀ x hh Z Sys moduli C Y₀)
    (r₁ r₂ : γ ⊕ Column M₀ → α)
    (σ : Gal(K/ℚ)) (Y : γ → Column M₀ → 𝓞 K)
    (t₀ : ι₀ → ℝ) (U₀ : ℝ)

variable [e : DecidableEq (γ ⊕ Column M₀)] (b : Fin (G^2)) (i : J)
local notation "A₁" => C.batch p b V β A₀ x r₁
local notation "A₂" => C.batch p b V β A₀ x r₂
local notation "T₁" => times V hh Z D'.t D'.N D'.u

omit [Nonempty m] [Nonempty α] [Nonempty J] in
theorem main_eq :
    D'.main r₁ r₂ σ Y t₀ U₀ b i =
    C.leftMachine p σ Y t₀ U₀ A₁ A₂ T₁ D'.z (moduli i) := by
  unfold main
  rw [Subsingleton.elim (OrderedEquality.eqRows (γ:=γ) (Q:=M₀)) e]

omit [Nonempty m] [Nonempty α] [Nonempty J] in
theorem reserve_eq :
    D'.reserve r₁ r₂ σ Y t₀ U₀ b i =
    C.rightMachine p σ Y t₀ U₀ A₁ A₂ T₁ D'.z (moduli i) := by
  unfold reserve
  rw [Subsingleton.elim (OrderedEquality.eqRows (γ:=γ) (Q:=M₀)) e]

omit [Nonempty m] [Nonempty α] [Nonempty J] in
theorem combined_eq :
    D'.combined r₁ r₂ σ Y t₀ U₀ b i =
    C.sumMachine p σ Y t₀ U₀ A₁ A₂ T₁ D'.z (moduli i) := by
  unfold combined
  rw [Subsingleton.elim (OrderedEquality.eqRows (γ:=γ) (Q:=M₀)) e]

#print axioms main_eq
#print axioms reserve_eq
#print axioms combined_eq

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
