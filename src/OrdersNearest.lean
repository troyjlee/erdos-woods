import OrdersRuns

/-!
# A nearest-place estimate for arithmetic progressions

At a nonarchimedean place where the step is a unit, omit the nearest
term to zero.  The remaining product dominates the absolute value of
the squared factorial.  Each distance 1,...,n occurs at most twice.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

open Finset

namespace Progression
variable (v : FinPlace K) {n j i : ℕ}


private def side (j i : ℕ) : Bool × ℕ :=
  (decide (i < j), (i-j)+(j-i)-1)

private theorem side_inj : Set.InjOn (side j) ↑((range n).erase j) := by
  intro a ha b hb h
  simp [side] at ha hb h
  omega

private theorem allocated (hj : j < n) :
    ((range n).erase j).image (side j) ⊆ (univ ×ˢ range n) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  simp [side] at hi ⊢
  omega

private def access (a : Bool × ℕ) := v.abv (a.2+1 : K)

private theorem factorial :
    v.abv (n.factorial : K) ^ 2 = ∏ a ∈ (univ ×ˢ range n), access v a := by
  simp only [access,prod_product,prod_const,card_univ,Fintype.card_bool,
    Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,Nat.cast_add,Nat.cast_one,map_prod]

theorem neighboring (hj : j < n) :
    v.abv (n.factorial : K) ^ 2 ≤ ∏ i ∈ (range n).erase j, v.abv ((i:K)-j) := by
  rw [factorial]
  refine (prod_le_prod_of_subset_of_le_one₀ (f:=access v) (allocated hj)
    (fun _ _ => AbsoluteValue.nonneg ..) (fun a _ _ => ?_)).trans ?_
  · simpa [access] using v.abv_le_one ((a.2 : 𝓞 K)+1)
  rw [prod_image side_inj]
  refine le_of_eq (prod_congr rfl fun i hi => ?_)
  have h : i ≠ j := (mem_erase.mp hi).1
  unfold access side
  change v.abv (↑(i - j + (j - i) - 1) + 1) = _
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega)]
  rcases h.lt_or_gt with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,zero_add,Nat.cast_sub h.le,
      ← neg_sub (i:K) j,map_neg_eq_map]
  rw [Nat.sub_eq_zero_of_le h.le,add_zero,Nat.cast_sub h.le]

theorem nearest {D : ℕ} {x : ℕ → K} (hj : j < n)
    (ha : ∀ i, x i - x j = D * ((i:K)-j)) (hd : v.abv D = 1)
    (hm : ∀ i < n, v.abv (x j) ≤ v.abv (x i)) :
    v.abv (n.factorial : K)^2 * v.abv (x j) ≤ ∏ i ∈ range n, v.abv (x i) := by
  rw [← prod_erase_mul _ _ (mem_range.mpr hj)]
  refine mul_le_mul_of_nonneg_right ((neighboring v hj).trans ?_)
    (AbsoluteValue.nonneg ..)
  refine prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg ..) ?_
  intro i hi
  have h := v.isNonarchimedean (x i) (-x j)
  rw [← sub_eq_add_neg,ha,map_mul,hd,one_mul,map_neg_eq_map,max_eq_left
    (hm i (mem_range.mp (mem_erase.mp hi).2))] at h
  exact h

#print axioms nearest
end Progression
end ErdosWoods.Comparison.Orders.Tree
