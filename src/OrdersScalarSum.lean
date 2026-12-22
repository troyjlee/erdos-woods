import OrdersScalarDepth
import SelectedNullTotals

/-! # Total prior savings at the finite places -/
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


open Jets Selected
variable (S : Finset ℕ) (Q : ∀ v : FinPlace K, Prism v.resPrime K)
    {cuts : FinPlace K → Finset ℝ}
    (Y : ∀ v : FinPlace K, Haar.Division (Haar.base v.resPrime) (cuts v)) [IsGalois ℚ K]

omit [DecidableEq α] in
theorem near_sum (ℓ : ℕ) :
    ∑ v ∈ points K S, v.place.weight * nearCredit (α:=α) p J v (Q v) (Y v) ℓ =
      Fintype.card (slices p α) * (∑ i : R,
        ((∑ l, finitePair F₀ S Q Y (Function.curry (J i l)) / s.share l)
          + (∑ v ∈ points K S, v.place.weight * (-log (v.abv (ℓ:K)))) *
            boardMass F₀ (Function.curry (fun w => ∑ l, J i l w)))) := by
  simp only [nearCredit,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,mul_left_comm
    (FinPlace.place _).weight (Fintype.card (slices p α):ℝ) _,←mul_sum]
  congr 1
  simp only [Active.boardCredit,Active.frontCredit,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add,sum_add_distrib,sum_mul,mul_assoc]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [finitePair,sum_div,mul_div_assoc]

#print axioms near_sum
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
