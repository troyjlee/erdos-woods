import SpectralJointMargins

/-!
# Budget estimates for the paired comparison
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical
variable {I X : Type} [Fintype I]
  {W : (X → ℕ) → ℝ} {T δ : ℝ} {c : I → X → ℕ} {core : Set X}
  {M k a l b m Z K d C : ℕ}

theorem full_price (hK : 0 < K) (he : 0 ≤ δ) (ht : 0 ≤ T) :
    allowance C m ^2 * excess T (2*δ) k a ≤
      allowance C m ^2 * mainRate T δ K k a +
        K * (allowance C m ^2 * mainRate T δ K k a) := by
  have hK₀ : (K:ℝ) ≠ 0 := by positivity
  have hp : 0 ≤ pureRate k a := by unfold pureRate; positivity
  have h : (K:ℝ) * (T / ((2^k-1:ℕ):ℝ) / K) = T / ((2^k-1:ℕ):ℝ) :=
    mul_div_cancel₀ _ hK₀
  rw [← mul_assoc (K:ℝ),mul_comm (K:ℝ),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold mainRate excess
  rw [mul_add (K:ℝ),h]
  have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (show 0 ≤ 2*δ*(pureRate k a+2) by positivity)
  have := div_nonneg (div_nonneg ht (Nat.cast_nonneg (α:=ℝ) (2^k-1))) (Nat.cast_nonneg (α:=ℝ) K)
  linarith

theorem pure_price (ht : 0 ≤ T) :
    allowance C m ^2 * excess 0 (2*δ) k a ≤
      allowance C m ^2 * mainRate T δ K k a := by
  unfold excess mainRate
  rw [zero_div,zero_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

theorem pair_price (hK : 0 < K) (he : 0 ≤ δ) (ht : 0 ≤ T)
    (hd : (K:ℝ)*d ≤ allowance C m) :
    extraCost T δ C m k a d + allowance C m ^2 * tailRate T δ K +
      2 * (T * (d:ℝ)^2) ≤ allowance C m ^2 * auxRate T δ K k a := by
  have h : (d:ℝ)^2 ≤ allowance C m ^ 2 / (K:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (by positivity) hd _
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2^(k+1)*4+2)*T by positivity)
  have h'' := mul_nonneg (sq_nonneg (allowance C m)) he
  unfold extraCost tailRate auxRate
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h',h'']

#print axioms pair_price
end ErdosWoods.Comparison.Orders.Null
