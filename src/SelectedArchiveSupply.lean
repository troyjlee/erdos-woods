import SelectedArchiveTranslate
import SpectralSelectionMesh

/-! # Reading the actual current block on translated labels -/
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


def Shows (f : R → α) (M : Pattern K s k F₀.Piece)
    (s₀ : α → Fin (k+1)) : Prop :=
  ∀ i l τ, M l τ (s₀ (f i)) = Active.target (J i) l (τ⁻¹*ρ)

variable {X : Type} {A₁ : Env X} (y : slices p α × R → Raw K m A₁ dir)
    (h : Shows J ρ r A symbol)

omit [Nonempty m] in
theorem exposed (h : Shows J ρ r A symbol) :
    lines y ((D.registry p b V β r).family V.scheme Z.timeAt hh) (D.past p b V β r)ᶜ t =
    ∑ i, ((y i).rotate ρ).solo (Active.tag (J i.2) (exp_pos (Z.cand p b)) hh) t := by
  rw [D.current_lines p b V β r hh Z y t]
  refine sum_congr rfl fun i _ => ?_
  rw [Active.solo_turn]
  simp only [h _ _ _]
  rfl

omit [Nonempty m] in
theorem exposed_one (h : Shows J ρ r A symbol) (i : slices p α × R) :
    ((y i).rotate ρ).solo (Active.tag (J i.2) (exp_pos (Z.cand p b)) hh) t ≤
      lines y ((D.registry p b V β r).family V.scheme Z.timeAt hh) (D.past p b V β r)ᶜ t := by
  rw [D.exposed p b V β r hh Z J ρ t y h]
  exact single_le_sum (f:=fun i : slices p α × R =>
    ((y i).rotate ρ).solo (Active.tag (J i.2) (exp_pos (Z.cand p b)) hh) t)
    (fun _ _ => zero_le) (mem_univ i)

#print axioms exposed
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
