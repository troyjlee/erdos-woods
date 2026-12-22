import SpectralProjection

/-!
# The product of successive residual lengths is the absolute determinant
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I : Type} [Fintype I] [LinearOrder I] (A : Matrix I I ℂ)

def earlier (i : I) := univ.filter (· < i)

@[simp] theorem mem_earlier {i j : I} : j ∈ earlier i ↔ j < i := by simp [earlier]

theorem perpendicular {i j : I} (h : i < j) :
    inner ℂ (perp A earlier i) (perp A earlier j) = 0 := by
  have hu : previous A earlier i ≤ previous A earlier j := by
    refine Submodule.span_mono (Set.image_mono ?_)
    exact fun k hk => mem_earlier.mpr ((mem_earlier.mp hk).trans h)
  apply perp_orthogonal
  have hi := before A earlier (mem_earlier.mpr h)
  simpa only [sub_sub_cancel] using (previous A earlier j).sub_mem hi
    (hu (projection A earlier i))

def reduced : Matrix I I ℂ := Matrix.of fun i k => perp A earlier i k

theorem reduced_det : (reduced A).det = A.det := by
  choose c hc h using perp_exists A earlier
  let C : Matrix I I ℂ := Matrix.of c
  have hC : (1-C).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [C,hc i j (by simpa using hij.not_gt),hij.ne]
  have hd : (1-C).det = 1 := by
    rw [det_of_isLowerTriangular _ hC]
    exact prod_eq_one fun i _ => by simp [C,hc i i (by simp)]
  have he : reduced A = (1-C)*A := by
    rw [sub_mul,one_mul]
    ext i k
    exact h i k
  rw [he,Matrix.det_mul,hd,one_mul]

theorem reduced_gram :
    reduced A * (reduced A)ᴴ =
      diagonal (fun i => (‖perp A earlier i‖ : ℂ)^2) := by
  ext i j
  have e : (reduced A * (reduced A)ᴴ) i j =
      inner ℂ (perp A earlier j) (perp A earlier i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [e,Matrix.diagonal_apply]
  split
  · subst j
    exact inner_self_eq_norm_sq_to_K _
  next h =>
    rcases lt_or_gt_of_ne h with hl|hl
    · rw [← inner_conj_symm,perpendicular A hl,map_zero]
    · exact perpendicular A hl

theorem perp_product : ∏ i, ‖perp A earlier i‖ = ‖A.det‖ := by
  have he := congrArg (fun M : Matrix I I ℂ => ‖M.det‖) (reduced_gram A)
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,reduced_det,norm_mul,norm_star,
    Matrix.det_diagonal,norm_prod,norm_pow,Complex.norm_real,norm_norm,Finset.prod_pow] at he
  nlinarith [show 0 ≤ ∏ i, ‖perp A earlier i‖ from prod_nonneg fun _ _ => norm_nonneg _,
    norm_nonneg A.det]

theorem perp_pos (hd : A.det ≠ 0) (i : I) : 0 < ‖perp A earlier i‖ := by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro h
  exact (norm_ne_zero_iff.mpr hd) ((perp_product A).symm.trans
    (prod_eq_zero (mem_univ i) h.symm))

theorem gs_sum (hd : A.det ≠ 0) : ∑ i, gs A earlier i = log ‖A.det‖ := by
  rw [← perp_product, Real.log_prod (fun i _ => (perp_pos A hd i).ne')]
  rfl

#print axioms gs_sum

end ErdosWoods.Comparison.Orders.Metric
