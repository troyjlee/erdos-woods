import SelectedCascadeBlock
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
/-! The real Jacobi changes behind the coupled Gaussian estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Jacobi
open scoped Matrix.Norms.L2Operator
open Matrix
variable {D : Type} [Fintype D]

def size (x : D → ℂ) : ℝ := (star x ⬝ᵥ x).re

theorem size_eq (x : D → ℂ) : size x = ∑ i, ‖x i‖ ^ 2 := by
  unfold size dotProduct
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (conj (x i) * x i).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem size_euclidean (x : EuclideanSpace ℂ D) :
    size x.ofLp = ‖x‖^2 := by
  rw [size_eq,PiLp.norm_sq_eq_of_L2]

theorem size_nonneg (x : D → ℂ) : 0 ≤ size x := by
  rw [size_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem size_zero : size (0 : D → ℂ) = 0 := by
  simp [size_eq]

@[simp] theorem size_star (x : D → ℂ) : size (star x) = size x := by
  rw [size,star_star,dotProduct_comm]
  rfl

theorem flip (x y : D → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [star_dotProduct]
  exact Complex.conj_re _

theorem size_neg_le (x y : D → ℂ) :
    2 * (x ⬝ᵥ y).re ≤ size x + size y := by
  have h := size_nonneg (star x - y)
  rw [size, star_sub, star_star,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm x (star x)] at h
  have he := flip (star x) y
  rw [star_star] at he
  simp only [Complex.sub_re] at h
  unfold size
  linarith only [h,he]

def Strict (A : Matrix D D ℂ) := ∀ x ≠ 0, size (A *ᵥ x) < size x

theorem Strict.bound {A : Matrix D D ℂ} (h : Strict A) (x) :
    size (A *ᵥ x) ≤ size x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (h x hx).le

theorem Strict.op {A : Matrix D D ℂ} (h : Strict A) : ‖A‖ < 1 := by
  rw [l2_opNorm_def]
  let F : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D :=
    (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  change ‖F‖ < 1
  obtain ⟨x,hx,hmax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ D) 1).exists_isMaxOn
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩ F.continuous.norm.continuousOn
  apply lt_of_le_of_lt (b:=‖F x‖)
  · exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      fun y hy => hmax (show y ∈ Metric.closedBall 0 1 by simp [hy])

  by_cases hx0 : x.ofLp = 0
  · have h0 : x = 0 := by ext i; exact congrFun hx0 i
    simp [h0]
  have hh : size (F x).ofLp < size x.ofLp := h _ hx0
  rw [size_euclidean,size_euclidean] at hh
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  nlinarith [norm_nonneg x]

theorem Strict.of_norm {A : Matrix D D ℂ} (h : ‖A‖ < 1) : Strict A := by
  intro x hx
  let v : EuclideanSpace ℂ D := (EuclideanSpace.equiv D ℂ).symm x
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hx (congrArg WithLp.ofLp h)
  have hl := (Matrix.l2_opNorm_mulVec A v).trans_lt (mul_lt_of_lt_one_left hv h)
  have he := pow_lt_pow_left₀ hl (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [← size_euclidean,← size_euclidean] at he
  exact he

#print axioms Strict.op
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
