import SpectralPlacement
import SpectralSelectedPrices

/-!
# Common readings averaged over the candidates and prefix sample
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

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))

variable {V} (C : Config V symbol penalty H B n (G^2))


namespace Selection
variable {p β A₀ x hh Z Sys moduli C} (D' : Selection p β A₀ x hh Z Sys moduli C Y)

open OAI.NumberTheory.Beal.Width


def observed {R' : Type} [Fintype R'] [DecidableEq R'] (s : R' → α)
    (W' : Matrix R' R' (𝓞 K)) (y : R' → ℝ) :=
  𝔼 b, (D'.cost b).value s W' y

omit [Nonempty m] [LinearOrder R] [Profiles] in
theorem observed_eq {R' : Type} [Fintype R'] [DecidableEq R'] (s : R' → α)
    (W' : Matrix R' R' (𝓞 K)) (y : R' → ℝ) :
    D'.observed s W' y = 𝔼 b, 𝔼 i, C.readAt p b V β A₀ x hh Z Sys s
      D'.t D'.N D'.u D'.z (moduli i) W' y := rfl

variable [Nonempty (Fin (G^2))] (P₁ : Placement V symbol G p r req lengths)
include P₁
omit [Fintype R] [Fintype L] [DecidableEq α] [Fintype α] [LinearOrder R] [Nonempty α] [Profiles] in
theorem length_pos (l : L) : 0 < lengths l := by
  rw [← P₁.length (Classical.arbitrary _) l]
  exact Band.len_pos _

omit [Fintype L] [LinearOrder R] [Nonempty m] [Profiles] [Nonempty α] [Nonempty J] in
theorem req_le (l : L) (i : R) : req l i ≤ D'.j := by
  rw [P₁.orders (Classical.arbitrary _)]
  exact (card_le_univ _).trans D'.enough

#print axioms observed_eq
#print axioms length_pos
#print axioms req_le

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
