import SpectralProjection

/-!
# Dual description of a residual through vanishing earlier rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I R : Type} [Fintype I] [Fintype R]
  (A : Matrix I R ℂ) (p : I → Finset I)


omit [Fintype I] in
theorem eval_perp (i : I) (z : EuclideanSpace ℂ R)
    (hz : ∀ j ∈ p i, inner ℂ z (vec A j) = 0) :
    inner ℂ z (vec A i) = inner ℂ z (perp A p i) := by
  have h : ∀ u ∈ previous A p i, inner ℂ z u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      exact hz j hj
    | zero => simp
    | add _ _ _ _ ex ey => rw [inner_add_right,ex,ey,add_zero]
    | smul _ _ _ ex => rw [inner_smul_right,ex,mul_zero]
  exact sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans (h _ (projection A p i)))

omit [Fintype I] in
theorem perp_dot (i : I) (z : R → ℂ) (hz : ∀ j ∈ p i, A j ⬝ᵥ z = 0) :
    ‖A i ⬝ᵥ z‖ ≤ ‖perp A p i‖ * √(quad z) := by
  let w : EuclideanSpace ℂ R := WithLp.toLp 2 (star z)
  have he (j : I) : inner ℂ w (vec A j) = A j ⬝ᵥ z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [w,vec]
  have hn : ‖w‖ = √(quad z) := by simp [PiLp.norm_eq_of_L2,w,quad]
  rw [← he,eval_perp A p i w (fun j hj => (he j).trans (hz j hj)),← hn,mul_comm]
  exact norm_inner_le_norm _ _

omit [Fintype I] in
theorem perp_le_iff (i : I) {u : ℝ} (hu : 0 ≤ u) :
    ‖perp A p i‖ ≤ u ↔ ∀ z : R → ℂ, (∀ j ∈ p i, A j ⬝ᵥ z = 0) →
      ‖A i ⬝ᵥ z‖ ≤ u * √(quad z) := by
  refine ⟨fun h z hz => (perp_dot A p i z hz).trans
    (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)),fun h => ?_⟩
  let w := perp A p i
  let z := star w.ofLp
  have he (j : I) : A j ⬝ᵥ z = inner ℂ w (vec A j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have hs (j : I) (hj : j ∈ p i) : inner ℂ w (vec A j) = 0 :=
    inner_eq_zero_symm.mp (perp_orthogonal A p i _ (before A p hj))
  have hl : √(quad z) = ‖w‖ := by simp [z,quad,PiLp.norm_eq_of_L2]
  have hh := h z (fun j hj => (he j).trans (hs j hj))
  rw [hl,he,eval_perp A p i w hs] at hh
  change ‖inner ℂ w w‖ ≤ u * ‖w‖ at hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hh
  change ‖w‖ ≤ u
  nlinarith [norm_nonneg w]

#print axioms perp_le_iff

end ErdosWoods.Comparison.Orders.Metric
