import OrdersPowerProjection
import SelectedArchiveSupply

/-! # The common initial width before the selected letter -/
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


def freeWidth (p : Fin n) (penalty : α → ℝ) (w : ℝ) (u : slices p α) :=
  w - ∑ j, penalty (u j)

omit [Fintype R] [DecidableEq α] [Fintype α] in
theorem width_selected (hπ : ∀ x, 0 ≤ penalty x) (w : ℝ) (i : slices p α × R) :
    width penalty w (insertAt p r i) ≤ freeWidth p penalty w i.1 := by
  unfold width freeWidth
  refine sub_le_sub_left ?_ _
  have h := Tensor.depth_peel (R:=fun _ => α) p (fun _ => penalty) (r i.2,i.1)
  exact (le_add_of_nonneg_left (hπ _)).trans_eq h.symm

omit [DecidableEq α] in
theorem freeWidth_mean [Nonempty α] (penalty : α → ℝ) (w : ℝ) :
    (𝔼 i : slices p α, freeWidth p penalty w i) =
      w - (n - 1 : ℝ)*(𝔼 j, penalty j) := by
  simp only [freeWidth,expect_sub_distrib,expect_const univ_nonempty,expect_sum_comm]
  have hh (a : {a // a ≠ p}) : (𝔼 u : slices p α, penalty (u a)) = 𝔼 j, penalty j :=
    (UniformMap.coord (fun _ : {a // a ≠ p} => α) a).average penalty
  simp_rw [hh,sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,Fintype.card_fin]
  rw [Nat.cast_sub (show 1 ≤ n from p.pos), Nat.cast_one]

#print axioms freeWidth_mean
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
