import SelectedArchiveSupply

/-! # Individual distant charges in the scaled model -/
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

variable {m' : ℕ} (hm : 0 < m') (v : FinPlace K)

def pastBand (a : V.Index n c) :=
  (V.scheme.physical Z.timeAt hh a).scale (exp (-Z.cand p b)) (exp_pos _)

theorem past_recover (a : V.Index n c) :
    (pastBand p b V hh Z a).scale (exp (Z.cand p b)) (exp_pos _) =
      V.scheme.physical Z.timeAt hh a := by
  rw [pastBand,Band.scale_scale]
  simp only [exp_neg,mul_inv_cancel₀ (exp_pos _).ne',Band.scale_one]

theorem past_length (a : V.Index n c) :
    (pastBand p b V hh Z a).len = (V.scheme.band a).len + 2*ε := by
  rw [pastBand,Band.len_scale,Cells.physical_len]

def remoteCredit (i : slices p α × R) (a : V.Index n c) :=
  let l := V.scheme.leaf a
  dividend (Active.interval (F:=F₀) l) (Active.target (J i.2) l)
    (pastBand p b V hh Z a) hm (V.scheme.label a) ρ v

def rebateAt :=
  ∑ i : slices p α × R, ∑ a ∈ D.pastCells p V β i.1, remoteCredit p b V hh Z J ρ hm v i a

omit [Nonempty m] in
theorem receives {X : Type} {A₁ : Env X} (y : slices p α × R → Raw K m A₁ dir)
    (h : Shows J ρ r A symbol)
    (ht : Active.halfPower s * (log v.resPrime.val / v.resPrime.val) ≤ t) :
    Arrived v (exp (Z.cand p b)) t y ((D.registry p b V β r).family V.scheme Z.timeAt hh)
      (D.past p b V β r)
      (fun i => remoteCredit p b V hh Z J ρ hm v ((D.registry p b V β r).entry i).1
        ((D.registry p b V β r).spot i)) := by
  intro i _
  let a := (D.registry p b V β r).spot i
  let j := ((D.registry p b V β r).entry i).1
  have hg := Active.target_earns (J j.2) (V.scheme.leaf a) (y j)
    (exp_pos (Z.cand p b)) hh (pastBand p b V hh Z a) hm (V.scheme.label a) ρ ht
    (D.exposed_one p b V β r hh Z J ρ t y h j)
  rw [past_recover] at hg
  exact hg

#print axioms receives
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
