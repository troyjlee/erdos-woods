import OrdersScalarEdges

/-! # Exact common-base discount on the currently selected terminal marks -/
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

variable {v : FinPlace K}
  (L : ScaledModel v (exp (Z.cand p b)))
  [IsGalois ℚ K] [Profiles] [L.WindowLaws] [NeZero ℓ]


open Jets
variable {Q : Prism v.resPrime K} {C : Finset ℝ} {Y : Haar.Division (Haar.base v.resPrime) C}


omit [Nonempty m] in
theorem near_terminal (h : Shows J ρ r A symbol) (hu : ∀ i l x, J i l x ≤ 1)
    (sub : F₀.panelCuts v.resPrime ⊆ C) (ha : Available v Q)
    (hr : ∀ i, Active.Deep (J i) Q Y t) (ht : 0 ≤ t) (N u t₀ : ℝ) :
    let W := D.batch p b V β A₀ x r
    let T := times V hh Z t₀ N u
    ((W.terminal T t).read L).UB ⊥
      (Asymptotic.const L.U (W.markersFace T t -
        I.mass * Fintype.card m * ∑ i : slices p α × R, Active.boardCredit (J i.2) Q Y)) := by
  let W := D.batch p b V β A₀ x r
  let T := times V hh Z t₀ N u
  let d := D.past p b V β r
  let V' := lines W.rawSignal (W.marksAt T) dᶜ t
  have hw : V' ≤ W.terminal T t := by
    exact le_add_self.trans_eq (split_lines W.rawSignal (W.marksAt T) d t).symm
  have he : V' = _ := D.exposed p b V β r hh Z J ρ t W.rawSignal h
  change ((marks W.rawSignal (W.marksAt T) t).read L).UB ⊥
    (Asymptotic.const L.U (budget dir m (W.marksAt T) t - _))
  rw [←tariff_marks (R:=W.rawSignal) (u:=t)]
  refine Archive.extend marks_windows ht hw ?_
  rw [he,Test.read_sum]
  have h₁ := Read.ub_finset_sup (d:=univ) fun i : slices p α × R => fun _ =>
    Active.solo_cost (Z:=L) (exp_pos _) hh (J i.2) ((W.rawSignal i).rotate ρ)
      (hu i.2) ht sub ha (hr i.2)
  refine (h₁.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
  rw [←map_sum,Asymptotic.const_le,sum_sub_distrib, ← mul_sum,map_sum]

#print axioms near_terminal
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
