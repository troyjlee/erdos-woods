import SpectralMeanSettled
import OrdersAuxiliaryBasis
import SpectralForwardMean

/-!
# Common selection data for every translated packet

The timing and the configuration are fixed before choosing a translated packet.
The same cost therefore applies to the pure, paired, and mixed tests.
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

structure Selection (p : Fin n) (β : Basis d ℤ (𝓞 K)) (A₀ : Method β m s)
    (x : (Fin n → α) → Source K m dir) (hh : 0 ≤ ε) (Z : V.Display n (G^2) U g)
    (Sys : System K) (moduli : J → ℕ) (C : Config V symbol penalty H B n (G^2))
    (Y : Auxiliary.Pool R G) where
  t : ℝ
  N : ℝ
  u : ℝ
  w : ℝ
  z : ℝ
  margin : ℝ
  spread : ℝ
  slack : ℝ
  radius : ℝ
  lower : J → ℝ
  j : ℕ
  columns : ∀ i, |column M A symbol penalty i| ≤ B
  height : 0 ≤ H
  tight : Tight β A₀ x hh Z Sys moduli symbol penalty H B t N u w spread
  wins : C.Wins p V β A₀ x hh Z Sys moduli columns height t N u w z slack
  spread_nonneg : 0 ≤ spread
  reaches : H ≤ radius
  radius_pos : 0 < radius
  starts : radius ≤ z
  depth : z+H+radius+n*H ≤ u
  log_bound : 4*(G:ℝ)^5 ≤ B
  ordered : t ≤ N
  small : Pitch η
  padded : 2*s.height*η ≤ ε
  delay : 3^s.height * u ≤ t
  mesh : V.Clear U
  precision : 0 ≤ δ
  margin_nonneg : 0 ≤ margin
  startup : Startup (c:=G^2) β A₀ x V penalty w margin
  penalty_le : ∀ i, penalty i ≤ B
  clearance : ∀ i, n*B + log (moduli i) + max (lower i) 0 ≤ w
  positive : 1 ≤ j
  enough : Fintype.card s.Leaf ≤ j
  remote : (G:ℝ)^6 < Real.log (V.clock.site none).resPrime.val
  nonzero : ∀ i, 0 < moduli i
  ready : ∀ i, ReadyAt (V.clock.site none) (Y.reduce K) (moduli i) j (lower i)

namespace Selection
variable {p β A₀ x hh Z Sys moduli C} (D' : Selection p β A₀ x hh Z Sys moduli C Y)

def width := meanResidual K penalty n D'.w moduli

def error := tolerance α H D'.slack D'.spread D'.radius

def fee := (Fintype.card R:ℝ) * (finrank ℚ K * (D'.margin+10))

def cost : Fin (G^2) → SelectedCost M A (V.clock.site none).resPrime symbol penalty H
    (4*(G:ℝ)^5) D'.width D'.error :=
  C.comparisonCost p β A₀ x hh Z Sys moduli D'.columns D'.height D'.z D'.tight D'.wins
    D'.spread_nonneg D'.reaches D'.radius_pos D'.starts D'.depth D'.log_bound

omit [Nonempty m] [LinearOrder R] [Profiles] in
theorem cost_eq {R' : Type} [Fintype R'] [DecidableEq R'] (s : R' → α)
    (W' : Matrix R' R' (𝓞 K)) (y : R' → ℝ) :
    (D'.cost b).value s W' y =
      C.meanRead p b V β A₀ x hh Z Sys moduli s D'.t D'.N D'.u D'.z W' y := rfl

#print axioms cost_eq

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
