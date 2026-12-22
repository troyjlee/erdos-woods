import OrdersPowerHistory
import OrdersStageLength

/-! # The logarithmic scale of high and low signal coordinates -/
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



open Filtration

omit [Fintype R] [Fintype α] [DecidableEq α] in
theorem current_height (hs : Shows J ρ r A symbol)
    (hj : ∀ i l w, J i l w ≤ 1) (i : R) (l : s.Leaf) :
    marked F₀.mesh A l (symbol (r i)) = boardLength F₀ (Function.curry (J i l)) := by
  let e : Gal(K/ℚ) ≃ Gal(K/ℚ) := (Equiv.inv _).trans (Equiv.mulRight ρ)
  rw [marked,boardLength]
  refine Fintype.sum_equiv e _ _ fun τ => ?_
  simp only [hs i l τ,Mesh.payment,Active.target,sum_filter,Layout.logarithmic]
  refine sum_congr rfl fun u _ => ?_
  change (if J i l (e τ,u) = 1 then u.val.len else 0) =
    (J i l (e τ,u) : ℝ) * u.val.len
  obtain h | h : J i l (e τ,u) = 0 ∨ J i l (e τ,u) = 1 := by
    have := hj i l (e τ,u); omega
  all_goals simp [h]

variable [IsGalois ℚ K]
omit [Fintype R] in
theorem signal_width (hs : Shows J ρ r A symbol)
    (hj : ∀ i l w, J i l w ≤ 1) (hδ : 0 ≤ δ) (i : slices p α × R) (l : s.Leaf) :
    let exactWidth := D.elapsed p V β i.1 l + boardLength F₀ (Function.curry (J i.2 l))
    let fact := log (factor (V.path β (D.itinerary p b r i)) l)
    exactWidth / Fintype.card Gal(K/ℚ) ≤ fact ∧
      fact ≤ exactWidth / Fintype.card Gal(K/ℚ) + n * (k * δ) := by
  dsimp only
  rw [← current_height r J ρ hs hj, D.layer_sum p b V β r i l, D.itinerary_eq p b r i,
    path_product,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,sum_div]
  have he : (0:ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  let f (a : Fin n) := symbol (insertAt p r i a)
  constructor
  · exact sum_le_sum fun a _ => (div_le_iff₀' he).mpr (V.accurate l (f a)).1
  calc
    _ ≤ ∑ a ∈ active n (p.val+1),
        (layerWidth V (f a) l / finrank ℚ K + k * δ) := by
      refine sum_le_sum fun a _ => ?_
      rw [←sub_le_iff_le_add,le_div_iff₀' he,mul_sub,sub_le_iff_le_add]
      refine (V.accurate l (f a)).2.trans (add_le_add le_rfl ?_)
      gcongr;exact Nat.le_of_lt_succ (f a).isLt
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin n).le)) (by positivity))

#print axioms signal_width
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
