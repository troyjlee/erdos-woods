import OrdersOldSplit
import SelectedArchiveRates

/-! # The cost of the two earlier histories on the paired alphabet -/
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


def archiveExtra : Test K ((L₀).env.prod (R₀).env) :=
  D.pastPrice p b V β r hh Z t (D.signals p b V β A₀ x r Env.local_fst)

def archiveReserve : Test K ((L₀).env.prod (R₀).env) :=
  D.pastPrice p b V β r' hh Z t (D.signals p b V β A₀ x r' Env.local_snd)

def extras :=
  exp (Z.cand p b) * ((D.archiveExtra p b V β A₀ x r hh Z t r').fee +
    (D.archiveReserve p b V β A₀ x r hh Z t r').fee)

omit [Nonempty m]
theorem extras_eq {D' : Instructions F₀.mesh A P symbol penalty H B n c}
    (hd : D.pick = D'.pick) :
    D.extras p b V β A₀ x r hh Z t r' = D'.extras p b V β A₀ x r hh Z t r' := by
  cases D
  cases D'
  cases hd
  rfl

theorem extras_eventually {d₀ : ℝ} (hd : 0 < d₀) (U : ℝ) :
    ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
      D.extras p b V β A₀ x r hh Z t r' ≤ d₀ := by
  filter_upwards [D.old_inexpensive p b V β r hh t
    (D.signals p b V β A₀ x r (E:=(L₀).env.prod (R₀).env) Env.local_fst) (half_pos hd) U,
    D.old_inexpensive p b V β r' hh t
    (D.signals p b V β A₀ x r' (E:=(L₀).env.prod (R₀).env) Env.local_snd) (half_pos hd) U]
    with g ha hb
  intro Z
  rw [extras,mul_add]
  exact (add_le_add (ha Z) (hb Z)).trans_eq (add_halves _)

#print axioms extras_eventually
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
