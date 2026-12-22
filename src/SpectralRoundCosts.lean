import SpectralClipError

/-!
# Moments needed in one round of auxiliary exchanges

Products in a single class use the same index. Across different
classes only the change of the first moment is needed, since the
exterior auxiliary order there is constant in the index.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {m u a h k l p b : ℕ}

def row (u a : ℝ) (h l : ℕ) (i : Rows (2*m)) := u + a * ((up h i:ℝ) - dn l i)

theorem cast (z : ℕ) (hu : a*m ≤ u) (h l : ℕ) (i : Rows (2*m)) :
    ((z + level u a h l i : ℕ):ℝ) = row (z + (u:ℝ)) a h l i := by
  rw [Nat.cast_add, real_level hu]
  unfold row
  ring

variable (U V A B : ℝ) (m h k : ℕ)

theorem row_sum (l : ℕ) :
    ∑ i : Rows (2*m), row U A h l i = rank (2*m)*U + A*(moment m h - moment m l) := by
  unfold row
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    dn_total m l (fun x => (x:ℝ))]
  simp [ErdosWoods.Comparison.Orders.Symmetric.rank, moment]

theorem pair :
    ∑ i : Rows (2*m), row U A h h i * row V B h h i =
      rank (2*m) * (U*V) + 2*square m h*(A*B) := by
  have he (i : Rows (2*m)) : row U A h h i * row V B h h i =
      U*V + (V*A+U*B)*((up h i:ℝ) - dn h i) +
        ((up h i:ℝ) - dn h i)^2 * (A*B) := by unfold row; ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,← sum_mul,center,deviation,
    mul_zero,add_zero,card_univ,nsmul_eq_mul]
  simp [ErdosWoods.Comparison.Orders.Symmetric.rank]

def twin :=
  ∑ i : Rows (2*m), (row U A h h i * row V B h h i - row U A k k i * row V B k k i)

theorem twin_cost : twin U V A B m h k = -2 * (square m k - square m h) * (A*B) := by
  rw [twin,sum_sub_distrib,pair,pair]
  ring

def separate :=
  ∑ i : Rows (2*m), ((row U A h h i - row U A k h i) * (V - B*h) +
    (row U A k h i - row U A k k i) * (V + B*k))

theorem separate_cost : separate U V A B m h k =
    (square m k-square m h+defect m h k) * (A*B) := by
  rw [separate,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,sum_sub_distrib,
    row_sum,row_sum,row_sum,defect]
  ring

#print axioms twin_cost
#print axioms separate_cost
end ErdosWoods.Comparison.Orders.Filtration.Clip
