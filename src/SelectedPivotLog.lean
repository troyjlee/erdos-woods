import SelectedDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Norm and log-price forms of the descending row minimum
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix

open Real

def rowNorm {n : ℕ} (x : Rows n → ℂ) := √(rowSq x)

theorem rowNorm_scaled {n : ℕ} (x : Rows n → ℂ) :
    rowNorm x = √(∑ k, ‖x k * ((√(n.choose k.val : ℝ) : ℂ)⁻¹)‖ ^ 2) := by
  unfold rowNorm rowSq
  apply congrArg Real.sqrt
  apply sum_congr rfl
  intro k _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]

variable (n : ℕ) (M : Pairing ℂ)

theorem pivot_norm_min (h : M.det ≠ 0) (i : Rows n) :
    IsLeast (rowNorm '' {x | x - rho n M i ∈ rowTail n M i}) (√(pivotSq n M i)) := by
  refine ⟨⟨_,ortho_mem n M i,congrArg Real.sqrt (ortho_sq n M h i)⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact sqrt_le_sqrt ((pivot_sq_min n M h i).2 ⟨x,hx,rfl⟩)

theorem pivot_norm_unit (h : ‖M.det‖ = 1) (i : Rows n) :
    IsLeast (rowNorm '' {x | x - rho n M i ∈ rowTail n M i})
      ((√(firstSq M)) ^ i.val /
        ((√(firstSq M)) ^ (n-i.val) * √(n.choose i.val:ℝ))) := by
  have hdet : M.det ≠ 0 := by intro hm; simp [hm] at h
  have hp := firstSq_pos M hdet
  convert pivot_norm_min n M hdet i using 1
  rw [← Real.sqrt_sq (by positivity :
    0 ≤ (√(firstSq M)) ^ i.val /
      ((√(firstSq M)) ^ (n-i.val) * √(n.choose i.val:ℝ)))]
  apply congrArg Real.sqrt
  rw [div_pow,mul_pow,← pow_mul,Nat.mul_comm i.val,pow_mul,sq_sqrt hp.le,
    ← pow_mul,Nat.mul_comm (n-i.val),pow_mul,sq_sqrt hp.le,
    sq_sqrt (Nat.cast_nonneg _),pivotSq,h,one_pow,one_div,inv_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem log_pivot (h : M.det ≠ 0) (i : Rows n) :
    log (√(pivotSq n M i)) =
      (2 * (i.val:ℝ) - n) * (log (firstSq M) / 2)
        + (n - (i.val:ℝ)) * log ‖M.det‖ - log (n.choose i.val) / 2 := by
  have hf := firstSq_pos M h
  have hp := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  rw [log_sqrt (pivotSq_pos n M h i).le,pivotSq,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_div (by positivity) hf.ne',
    log_pow,Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  ring

/-- Summing over a block separates the three powers of the pivot formula. -/
theorem log_pivot_sum (h : M.det ≠ 0) (I : Finset (Rows n)) :
    ∑ i ∈ I, log (√(pivotSq n M i)) =
      (∑ i ∈ I, (2 * (i.val:ℝ) - n)) * (log (firstSq M) / 2) +
      (∑ i ∈ I, (n - (i.val:ℝ))) * log ‖M.det‖ -
      ∑ i ∈ I, log (n.choose i.val) / 2 := by
  simp_rw [log_pivot n M h]
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul]

end ErdosWoods.Comparison.Orders.Symmetric
