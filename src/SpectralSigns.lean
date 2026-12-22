import SpectralIntervalReflection

/-!
# Sign blocks of the common quadratic form

For a column i, the first factor uses the order starting on its side
of the origin. The opposite order is split into the two complementary
sets of row indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

/-- The negative intervals precede every positive interval. -/
structure Signs (D : Type) [LinearOrder D] where
  neg : D → Bool
  first : ∀ {i j}, neg i = true → neg j = false → i < j

variable (u : Signs D)

open OrderDual

def factor (neg : Bool) : Matrix D D ℝ :=
  if neg then J.T else Matrix.of fun i j => J.reflect.T (toDual i) (toDual j)

theorem factor_diag (neg : Bool) (i : D) : 0 < J.factor neg i i := by
  cases neg
  · exact J.reflect.T_positive _
  · exact J.T_positive _

theorem gram (neg : Bool) (i j : D) :
    ∑ k, J.factor neg k i * J.factor neg k j = J.form i j := by
  cases neg
  · rw [J.invariant]
    exact Fintype.sum_equiv toDual _ _ fun _ => rfl
  · rfl

def R : Matrix D D ℝ := Matrix.of fun k i => J.factor (u.neg i) k i
def L : Matrix D D ℝ := Matrix.of fun k i =>
  if u.neg k = u.neg i then J.factor (!u.neg i) k i else 0
def H : Matrix D D ℝ := Matrix.of fun k i =>
  if u.neg k = u.neg i then 0 else J.factor (!u.neg i) k i

def G : Matrix D D ℝ := Matrix.of fun i j =>
  if u.neg i = u.neg j then J.form i j else 0
def K : Matrix D D ℝ := Matrix.of fun i j =>
  if u.neg i = u.neg j then 0 else -J.form i j

theorem R_zero (hne : u.neg i ≠ u.neg j) : J.R u i j = 0 := by
  cases hi : u.neg i <;> cases hj : u.neg j <;> simp [hi,hj] at hne
  · rw [R,of_apply,hj]
    exact J.T_upper (u.first hj hi)
  · rw [R,of_apply,hj]
    exact J.reflect.T_upper (i:=toDual i) (j:=toDual j) (u.first hi hj)

theorem G_symm : (J.G u)ᵀ = J.G u := by
  ext i j
  simp only [transpose_apply,G,of_apply,J.form_symm j i,eq_comm (a:=u.neg j) (b:=u.neg i)]

theorem K_symm : (J.K u)ᵀ = J.K u := by
  ext i j
  simp only [transpose_apply,K,of_apply,J.form_symm j i,eq_comm (a:=u.neg j) (b:=u.neg i)]

theorem R_gram : (J.R u)ᵀ * J.R u = J.G u := by
  ext i j
  rw [mul_apply,G,of_apply]
  by_cases he : u.neg i = u.neg j
  · simp only [R,transpose_apply,of_apply,he,ite_true]
    exact J.gram _ _ _
  rw [ite_eq_right he]
  refine sum_eq_zero fun k _ => ?_
  rw [transpose_apply]
  by_cases hk : u.neg k = u.neg i
  · rw [J.R_zero u (fun h => he (hk.symm.trans h)),mul_zero]
  · rw [J.R_zero u hk,zero_mul]

theorem R_cross : (J.R u)ᵀ * J.H u = -J.K u := by
  ext i j
  rw [mul_apply,neg_apply,K,of_apply]
  by_cases he : u.neg i = u.neg j
  · rw [ite_eq_left he,neg_zero]
    refine sum_eq_zero fun k _ => ?_
    rw [transpose_apply]
    by_cases hk : u.neg k = u.neg i
    · rw [H,of_apply,ite_eq_left (hk.trans he),mul_zero]
    · rw [J.R_zero u hk,zero_mul]
  rw [ite_eq_right he,neg_neg,←J.gram (u.neg i) i j]
  refine sum_congr rfl fun k _ => ?_
  rw [transpose_apply,H,of_apply]
  have h : (!u.neg j) = u.neg i := by
    revert he
    cases u.neg i <;> cases u.neg j <;> decide
  rw [h]
  split
  next hk =>
    have hz : J.factor (u.neg i) k i = 0 :=
      J.R_zero u (fun hh => he (hh.symm.trans hk))
    simp [R,hz]
  · rfl

#print axioms R_cross
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
