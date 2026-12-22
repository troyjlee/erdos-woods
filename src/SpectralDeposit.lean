import SpectralTwoDepth

/-!
# Cost of the two-depth tree with separate control on the three groups
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical

variable {X : Type} {a l b k : ℕ} (u : X → ℕ)
  (v : Fin (2^a * 2^l) → X → ℕ) (r : Fin (2^b) → X → ℕ)

def deposit (i : (twoDepth a l b k).Leaf) : X → ℕ :=
  Sum.elim (fun _ => u) (Sum.elim v r) (parts a l b k i)

theorem deposit_small (hu : ∀ x, u x ≤ 1) (hv : ∀ i x, v i x ≤ 1)
    (hr : ∀ i x, r i x ≤ 1) (i : (twoDepth a l b k).Leaf) (x : X) :
    deposit u v r i x ≤ 1 := by
  unfold deposit
  rcases parts a l b k i with j|j|j
  · exact hu x
  · exact hv j x
  · exact hr j x

variable (k) in
theorem deposit_sum (x : X) :
    (∑ i : (twoDepth a l b k).Leaf, deposit u v r i x) =
      ((2^k-1)*2^l) * u x + ((∑ i, v i x) + ∑ i, r i x) := by
  rw [← (parts a l b k).symm.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [deposit]

variable (k) in
theorem deposit_cost (W : (X → ℕ) → ℝ) {δ T : ℝ} (hv : ∀ i, W (v i) ≤ δ)
    (hr : ∀ i, W (r i) ≤ T) :
    (∑ i : (twoDepth a l b k).Leaf, W (deposit u v r i) / (twoDepth a l b k).share i) ≤
      (((2^k-1)*2^l:ℕ):ℝ) * 2^(k+l) * W u +
        (2^(k+1) * (2^a * 2^l)^2 * δ + 2^(k+1) * ((2:ℝ)^b)^2 * T) := by
  simp_rw [inverse_share,two_depth]
  rw [← (parts a l b k).symm.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [deposit,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr,partDepth]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    exact le_of_eq (by ring)
  · refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (by positivity :
      0 ≤ (2:ℝ)^(k+1+(a+l)))).trans_eq ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,pow_add]
    ring
  · refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (by positivity :
      0 ≤ (2:ℝ)^(k+1+b))).trans_eq ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring

#print axioms deposit_cost
end ErdosWoods.Comparison.Orders.Null
