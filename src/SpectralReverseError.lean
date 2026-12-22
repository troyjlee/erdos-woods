import SpectralReverseMatrix

/-!
# A uniform additive error in each reverse row before dividing by its prime
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

namespace Fitted
variable {M S} (F : Fitted M S) (Q : R → ℕ)

def allowance (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ) :=
  ∑ j, radius σ * ‖vec (weighted M S σ) j‖

theorem row_error (i : R) :
    ‖blend M S σ (fun j => σ (F.reverseMatrix Q i j:E)) -
      (Q i:ℂ) • blend M S σ (F.c σ i)‖ ≤ allowance M S σ := by
  rw [blend,blend,Finset.smul_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [smul_smul,←sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right (F.near σ Q i j) (norm_nonneg _)

theorem blend_bound (i : R) :
    ‖blend M S σ (fun j => σ (F.reverseMatrix Q i j:E))‖ ≤
      Q i * ‖perp (weighted M S σ) earlier i‖ + allowance M S σ := by
  have h := norm_sub_norm_le (blend M S σ (fun j => σ (F.reverseMatrix Q i j:E)))
    ((Q i:ℂ) • blend M S σ (F.c σ i))
  rw [norm_smul,Complex.norm_natCast] at h
  linarith only [h,F.row_error σ Q i,
    mul_le_mul_of_nonneg_left (F.optimal σ i) (Nat.cast_nonneg (α:=ℝ) (Q i))]

omit [NumberField E] [LinearOrder R] in
theorem combined (T : Matrix R R (𝓞 E)) (i : R) :
    ∑ k, ‖σ ((T*M) i k:E)‖^2 * (S k)^2 =
      ‖blend M S σ (fun j => σ (T i j:E))‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun k _ => ?_
  have he : blend M S σ (fun j => σ (T i j:E)) k =
      σ ((T*M) i k:E) * (S k:ℂ) := by
    simp [blend_apply,Matrix.mul_apply,weighted,sum_mul,mul_assoc]
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms blend_bound
#print axioms combined

end Fitted

end ErdosWoods.Comparison.Orders.Metric
