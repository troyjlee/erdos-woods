import OrdersOldBound
import SelectedArchivePair

/-! # The marker part of each pulled test separates exactly -/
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


variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
  {f : X → (D.batch p b V β A₀ x r).Space}
  (hf : E.Local (D.batch p b V β A₀ x r).env f)

def signals (i : slices p α × R) :=
  ((D.batch p b V β A₀ x r).rawSignal i).pull hf

omit [Nonempty m] [Fintype X] [Nonempty X]
theorem old_split (hs : Shows J ρ r A symbol) :
    ((D.batch p b V β A₀ x r).terminal (times V hh Z t 0 0) t).pull hf =
      (∑ i, ((D.signals p b V β A₀ x r hf i).rotate ρ).solo
        (Active.tag (J i.2) (exp_pos (Z.cand p b)) hh) t) +
      D.pastPrice p b V β r hh Z t (D.signals p b V β A₀ x r hf) := by
  rw [PacketBatch.terminal,marks_pull]
  change marks (D.signals p b V β A₀ x r hf) ((D.registry p b V β r).family V.scheme Z.timeAt hh) t = _
  rw [split_lines _ _ (D.past p b V β r),add_comm]
  exact congrArg (· + _) (D.exposed p b V β r hh Z J ρ t (D.signals p b V β A₀ x r hf) hs)

theorem old_empty (hb : ∀ i l τ, A l τ (symbol (r i)) = ∅) :
    ((D.batch p b V β A₀ x r).terminal (times V hh Z t 0 0) t).pull hf =
      D.pastPrice p b V β r hh Z t (D.signals p b V β A₀ x r hf) := by
  have hs : Shows (fun _ => fun _ => fun _ => 0) (1 : Gal(K/ℚ)) r A symbol := by
    intro i l τ
    simp [Active.target,hb]
  rw [D.old_split p b V β A₀ x r hh Z _ 1 t hf hs]
  rw [sum_eq_zero, zero_add]
  intro i _
  rw [Raw.solo,marks]
  exact sum_eq_zero fun i _ => by cases (show (0:ℕ) = 1 from i.2.property)

#print axioms old_split
#print axioms old_empty
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
