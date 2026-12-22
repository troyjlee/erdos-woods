import OrdersPowerHistory
import OrdersInexpensive
import SelectedArchiveLedger

/-! # Past markers have arbitrarily small translated price -/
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



variable {X : Type} [Fintype X] {E : Env X}
   (y : slices p α × R → Raw K m E dir)

def pastPrice :=
  lines y ((D.registry p b V β r).family V.scheme Z.timeAt hh) (D.past p b V β r) t

omit [Nonempty m] in
theorem old_inexpensive {d₀ : ℝ} (hd : 0 < d₀) (U : ℝ) :
    ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
      exp (Z.cand p b) * (D.pastPrice p b V β r hh Z t y).fee ≤ d₀ := by
  let R₀ := D.registry p b V β r
  let f := R₀.cellFee V.scheme hh y t
  let S := D.past p b V β r
  have h : Tendsto (fun g : ℝ => (∑ i ∈ S, |f i|) * (exp g)⁻¹) atTop (nhds 0) := by
    simpa only [Pi.inv_apply,mul_zero] using tendsto_exp_atTop.inv_tendsto_atTop.const_mul (∑ i ∈ S, |f i|)
  filter_upwards [h.eventually (gt_mem_nhds hd)] with g hg
  intro Z
  simp only [pastPrice,lines,map_sum,Book.family,Book.translated,Book.line_fee,mul_sum]
  refine le_trans ?_ hg.le
  rw [Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp only [past,mem_filter] at hi
  have hpos := D.earlier_gap p b V β i.1.1 hi.2
  have hz : exp (Z.cand p b) / exp (Z.timeAt (R₀.spot i)) ≤ (exp g)⁻¹ := by
    rw [← exp_neg,←exp_sub]
    have hh : Z.cand p b + g ≤ Z.timeAt (R₀.spot i) := Z.monotone hpos
    exact exp_le_exp.mpr (by linarith only [hh])
  rw [←mul_div_assoc,mul_comm (exp _),mul_div_assoc]
  exact mul_le_mul (le_abs_self _) hz (by positivity) (abs_nonneg _)

#print axioms old_inexpensive
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
