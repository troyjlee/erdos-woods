import SelectedArchiveCharged
import SpectralLeafFormula

/-! # Splitting the elapsed time into the charges of individual archived cells -/
set_option autoImplicit false
set_option maxHeartbeats 800000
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

open Filtration

def elapsed (i : slices p α) (l : s.Leaf) :=
  ∑ a ∈ D.pastCells p V β i, if V.scheme.leaf a = l then (V.scheme.band a).len else 0

def hours (i : slices p α × R) :=
  ∑ l, Active.remainder (J i.2 l) l (D.elapsed p V β i.1 l) 0

omit [Fintype R] in
lemma hours_eq (i : slices p α × R) :
    (Fintype.card Gal(K/ℚ) : ℝ) * D.hours p V β J i =
      ∑ a ∈ D.pastCells p V β i.1,
        (V.scheme.band a).len *
          (boardMass F₀ (Function.curry (J i.2 (V.scheme.leaf a))) / s.share (V.scheme.leaf a)) := by
  let c : ℝ := Fintype.card Gal(K/ℚ)
  have hc : c ≠ 0 := by unfold c; positivity
  let f (l : s.Leaf) := boardMass F₀ (Function.curry (J i.2 l)) / s.share l
  calc
    _ = ∑ l, D.elapsed p V β i.1 l * f l := by
      rw [hours,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      dsimp only [Active.remainder,f]
      simp only [add_zero]
      change c * (_ * (_ / c) / _) = _
      field_simp
    _ = _ := by
      simp only [elapsed,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp [ite_mul,f]

#print axioms hours_eq
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
