import OrdersOldPair

/-! # A single spacing suffices for every possible preceding path -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {w₀ : Size} {F₀ : Discount.Layout w₀} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k F₀.Piece}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions F₀.mesh A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face F₀.mesh A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q F₀.mesh A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

open ErdosWoods.Comparison.Orders.Radicals
variable (J : R → s.Leaf → Board K F₀ → ℕ)
  (ρ : Gal(K/ℚ)) (t : ℝ)


variable (r' : R → α)
local notation "L₀" => D.batch p b V β A₀ x r
local notation "R₀" => D.batch p b V β A₀ x r'

omit [Nonempty m]

theorem extras_uniform (symbol : α → Fin (k+1)) (penalty : α → ℝ)
    (H B : ℝ) (c : ℕ) {d₀ : ℝ} (hd : 0 < d₀) (U : ℝ) :
    ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
      ∀ C : Config V symbol penalty H B n c, ∀ p b,
        C.extras p b V β A₀ x r hh Z t r' ≤ d₀ := by
  have hs (j : Fin n → Fin c) (p : Fin n) (b : Fin c) :
      ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
        ∀ C : Config V symbol penalty H B n c, C.pick = j →
          C.extras p b V β A₀ x r hh Z t r' ≤ d₀ := by
    by_cases hj : ∃ C : Config V symbol penalty H B n c, C.pick = j
    · obtain ⟨L,hL⟩ := hj
      filter_upwards [L.extras_eventually p b V β A₀ x r hh t r' hd U] with g hg
      exact fun Z C he => (C.extras_eq p b V β A₀ x r hh Z t r' (he.trans hL.symm)).le.trans (hg Z)
    · exact Eventually.of_forall fun _ _ C he => (hj ⟨C,he⟩).elim
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun p =>
    eventually_all.mpr fun b => hs j p b] with g hg
  exact fun Z C p b => hg C.pick p b Z C rfl

#print axioms extras_uniform
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
