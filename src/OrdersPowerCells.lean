import SelectedArchiveShare
import SpectralAuxiliarySize

/-! # Width at one leaf in one occupied position -/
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



def spanAt (l : s.Leaf) (x : V.Index n c) : ℝ :=
  if V.scheme.leaf x = l then (V.scheme.band x).len else 0

def layerWidth (i : Fin (k+1)) (l : s.Leaf) :=
  V.width l + marked F₀.mesh A l i

theorem present_amount (i : Fin (k+1)) (l : s.Leaf) :
    (∑ x : V.Address c, if V.Present p b i β (p,x) then spanAt V l (p,x) else 0)
      = layerWidth V i l := by
  simp only [Address,Fintype.sum_sigma]
  rw [sum_eq_single l]
  · unfold layerWidth Palette.width marked
    rw [←sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Cell,Fintype.sum_sum_type]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hp (x) : V.Present p b i β (p,⟨l,τ,Sum.inr x⟩) := V.present_aux p b i β ⟨l,τ,x⟩
      simp only [hp,spanAt,scheme,ite_true,Sum.elim_inr]
      exact congrArg (· + (V.tape l τ).size) F₀.mesh.length
    · have hp (d : Fin c) (x) : V.Present p b i β (p,⟨l,τ,Sum.inl (d,x)⟩) ↔
          d = b ∧ x ∈ A l τ i := V.present_core p b i β d l τ x
      rw [Fintype.sum_prod_type]
      simp only [hp,ite_and,spanAt,scheme,ite_true,Sum.elim_inl,Mesh.payment]
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true]
      rw [←sum_filter]
      exact congrArg (fun t => ∑ u ∈ t, (F₀.mesh.band u).len) (by ext; simp)
  · intro j _ hj
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
      simp only [spanAt,scheme,hj,ite_false,ite_self]
  · simp

#print axioms present_amount
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
