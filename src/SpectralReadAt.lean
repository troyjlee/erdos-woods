import SpectralPriceRelabel
import OrdersSelectedCost
import OrdersDirectCost

/-!
# The price of a face restricted to a set of letters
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
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

/-- Put the selected index after the shared context. -/
def insertAt (p : Fin n) (r : R → α) (i : slices p α × R) : Fin n → α :=
  fiber p α (r i.2,i.1)

def chart (p : Fin n) (α : Type) : slices p α × α ≃ (Fin n → α) :=
  (Equiv.prodComm _ _).trans (fiber p α)

def context :=
  Tensor.box (fun l : {l // l ≠ p} => D.op p.val l)

def initial (z : ℝ) :=
  Tensor.profile z (fun l : {l // l ≠ p} => D.step p.val l)

def runMatrix (W : Matrix R R (𝓞 K)) :
    Matrix (slices p α × R) (slices p α × R) (𝓞 K) :=
  Matrix.of fun i j => W i.2 j.2 * D.context p i.1 j.1

def runDepth (z : ℝ) (a : R → ℝ) (i : slices p α × R) :=
  D.initial p z i.1 + a i.2

def itinerary (r : R → α) (i : slices p α × R) :=
  Appended symbol D.pick p b (insertAt p r i)

def observed (r : R → α) (t N u z : ℝ) (ℓ : ℕ)
    (W : Matrix R R (𝓞 K)) (a : R → ℝ) :=
  V.press β A₀ (fun i => x (insertAt p r i)) (D.itinerary p b r)
    hh Z G t N u ℓ (D.runMatrix p W) (D.runDepth p z a)

variable [DecidableEq R]

def changeAt (r : R → α) (t N u z : ℝ) (ℓ : ℕ)
    (W : Matrix R R (𝓞 K)) (a : R → ℝ) :=
  D.observed p b V β A₀ x hh Z G r t N u z ℓ W a -
    D.observed p b V β A₀ x hh Z G r t N u z ℓ 1 0

def readAt (r : R → α) (t N u z : ℝ) (ℓ : ℕ)
    (W : Matrix R R (𝓞 K)) (a : R → ℝ) :=
  D.changeAt p b V β A₀ x hh Z G r t N u z ℓ W a /
    (Fintype.card m * I.mass * Fintype.card (slices p α))

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
