import SelectedCascadeFlux
/-! A strictly contracting simultaneous sweep on the doubled slot space. -/
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

open scoped Matrix
theorem size_pair (w l : D → ℂ) : size (Sum.elim w l) = size w + size l := by
  rw [size_eq,Fintype.sum_sum_type,size_eq,size_eq]
  rfl

theorem size_both (x : D ⊕ D → ℂ) :
    size x = size (x ∘ Sum.inl) + size (x ∘ Sum.inr) := by
  rw [size_eq,Fintype.sum_sum_type,size_eq,size_eq]
  rfl

theorem norm_bound {M : Matrix D D ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, size (M *ᵥ x) ≤ r^2 * size x) : ‖M‖ ≤ r := by
  rw [l2_opNorm_def]
  let F : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D :=
    (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  change ‖F‖ ≤ r
  refine F.opNorm_le_bound hr fun x => ?_
  have hs : size (F x).ofLp ≤ r^2 * size x.ofLp := h _
  rw [size_euclidean,size_euclidean,← mul_pow] at hs
  exact le_of_sq_le_sq hs (by positivity)

namespace Gate
variable (G : Gate D)

def wrap (R : Matrix D D ℂ) :=
  fromBlocks (G.T * R) (G.F * Rᵀ) (-(G.C * R)) (G.Tᵀ * Rᵀ)

theorem wrap_mv (R : Matrix D D ℂ) (x) :
    G.wrap R *ᵥ x = Sum.elim
      (G.T *ᵥ R *ᵥ (x ∘ Sum.inl) + G.F *ᵥ Rᵀ *ᵥ (x ∘ Sum.inr))
      (G.Tᵀ *ᵥ Rᵀ *ᵥ (x ∘ Sum.inr) - G.C *ᵥ R *ᵥ (x ∘ Sum.inl)) := by
  rw [wrap,fromBlocks_mulVec,neg_mulVec,neg_add_eq_sub]
  simp only [← mulVec_mulVec]

structure Damping (R : Matrix D D ℂ) (r : ℝ) : Prop where
  pos : 0 ≤ r
  bound : r < 1
  fwd : ∀ x, size (R *ᵥ x) ≤ r^2 * size x
  rev : ∀ x, size (Rᵀ *ᵥ x) ≤ r^2 * size x

variable {R : Matrix D D ℂ} {r : ℝ}

theorem wrap_norm (h : Damping R r) : ‖G.wrap R‖ ≤ r := by
  apply norm_bound h.pos
  intro x
  rw [G.wrap_mv,size_pair,G.scatter,size_both x,mul_add]
  exact add_le_add (h.fwd _) (h.rev _)

theorem admissible (h : Damping R r) : IsUnit (1-G.wrap R).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one
    ((G.wrap_norm h).trans_lt h.bound))

#print axioms admissible
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
