import SpectralRealization

/-!
# Orthogonal residuals for finite predictor rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I R : Type} [Fintype I] [Fintype R]
  (A : Matrix I R ℂ) (p : I → Finset I)

def vec (i : I) : EuclideanSpace ℂ R := WithLp.toLp 2 (A i)
def previous (i : I) := Submodule.span ℂ ((vec A) '' (p i : Set I))
def perp (i : I) := vec A i - (previous A p i).starProjection (vec A i)
def gs (i : I) := log ‖perp A p i‖

omit [Fintype I] [Fintype R] in
theorem before {i j : I} (hj : j ∈ p i) : vec A j ∈ previous A p i :=
  Submodule.subset_span ⟨j,hj,rfl⟩

omit [Fintype I] in
theorem projection (i : I) : vec A i - perp A p i ∈ previous A p i := by
  rw [perp,sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ _

omit [Fintype I] in
theorem perp_orthogonal (i : I) (x : EuclideanSpace ℂ R) (h : x ∈ previous A p i) :
    inner ℂ x (perp A p i) = 0 :=
  (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K:=previous A p i) (vec A i)) x h

omit [Fintype I] in
theorem perp_min (i : I) {x : EuclideanSpace ℂ R} (h : vec A i - x ∈ previous A p i) :
    ‖perp A p i‖ ≤ ‖x‖ := by
  rw [perp,Submodule.starProjection_minimal]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
    (⟨vec A i - x,h⟩ : previous A p i)).trans ?_
  simp

omit [Fintype R] in
theorem previous_iff (i : I) (x : EuclideanSpace ℂ R) :
    x ∈ previous A p i ↔
    ∃ c : I → ℂ, (∀ j, j ∉ p i → c j = 0) ∧ ∑ j, c j • vec A j = x := by
  constructor
  · have he : (vec A) '' (p i : Set I) = Set.range (fun j : p i => vec A j.val) := by
      ext y
      simp
    rw [previous,he,Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨c,rfl⟩
    let d (j : I) := if hj : j ∈ p i then c ⟨j,hj⟩ else 0
    refine ⟨d,fun j hj => by simp [d,hj],?_⟩
    rw [← Finset.sum_subset (s₁:=p i) (subset_univ _) (fun j _ hj => by simp [d,hj])]
    rw [← Finset.sum_attach]
    exact sum_congr rfl fun j _ => by simp [d]
  rintro ⟨c,hc,rfl⟩
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ p i
  · exact Submodule.smul_mem _ _ (before A p hj)
  simp [hc j hj]

theorem perp_exists (i : I) :
    ∃ c : I → ℂ, (∀ j, j ∉ p i → c j = 0) ∧
      ∀ k, (perp A p i) k = A i k - ∑ j, c j * A j k := by
  obtain ⟨c,hc,h⟩ := (previous_iff A p i _).mp (projection A p i)
  refine ⟨c,hc,fun k => ?_⟩
  have he : perp A p i = vec A i - ∑ j, c j • vec A j := by rw [h,sub_sub_cancel]
  rw [he]
  simp [vec]

#print axioms perp_exists

end ErdosWoods.Comparison.Orders.Metric
