import SelectedCascadeBlock

/-!
# Triangular inversion allowing repeated frequencies in different columns

An off-diagonal entry can occur only at strictly increasing height.
A largest nonzero coordinate proves both invertibility and preservation
of this support restriction by the inverse.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Matrix Finset
open scoped Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

structure OrderedRows (h : D → ℝ) (A : Matrix D D ℝ) : Prop where
  pos : ∀ i, 0 < A i i
  support : ∀ i j, A i j ≠ 0 → i = j ∨ h i < h j

namespace OrderedRows
variable {h : D → ℝ} {A : Matrix D D ℝ} (r : OrderedRows h A)

omit [DecidableEq D] in
include r in
theorem highest (x : D → ℝ) (i : D) (hi : x i ≠ 0) :
    ∃ k, h i ≤ h k ∧ (A *ᵥ x) k ≠ 0 ∧ (A *ᵥ x) k = A k k * x k := by
  let s := univ.filter (fun j => x j ≠ 0)
  have hi' : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s h ⟨i,hi'⟩
  have hz : (A *ᵥ x) k = A k k * x k := by
    change ∑ j, A k j * x j = _
    refine sum_eq_single_of_mem k (mem_univ _) fun j hj hn => ?_
    by_cases h₁ : x j = 0
    · rw [h₁,mul_zero]
    have h₂ : A k j = 0 := by
      by_contra he
      exact ((r.support k j he).resolve_left hn.symm).not_ge (hm j (mem_filter.mpr ⟨hj,h₁⟩))
    rw [h₂,zero_mul]
  exact ⟨k,hm i hi',hz ▸ mul_ne_zero (r.pos k).ne' (mem_filter.mp hk).2,hz⟩

include r in
theorem regular : IsUnit A.det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  obtain ⟨x,hx,hh⟩ := exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨k,_,hn,_⟩ := r.highest x i hi
  exact hn (congrFun hh k)

include r in
theorem inverse_support (i j : D) (hi : A⁻¹ i j ≠ 0) : i = j ∨ h i < h j := by
  let x := fun k => A⁻¹ k j
  have hx (k : D) : (A *ᵥ x) k = if k = j then 1 else 0 := by
    change (A * A⁻¹) k j = _
    rw [mul_nonsing_inv _ r.regular,one_apply]
  by_cases he : i = j
  · exact .inl he
  right
  obtain ⟨k,hh,hk,_⟩ := r.highest x i hi
  have h' : k = j := by by_contra hn; exact hk (by rw [hx,ite_eq_right hn])
  subst k
  refine hh.lt_of_ne ?_
  intro eq
  have h₀ : (A *ᵥ x) i = A i i * x i := by
    change ∑ l, A i l * x l = _
    refine sum_eq_single_of_mem i (mem_univ _) fun l _ hn => ?_
    by_cases en : A i l = 0
    · rw [en,zero_mul]
    suffices x l = 0 by rw [this,mul_zero]
    by_contra hl
    obtain ⟨w,hw,hne,_⟩ := r.highest x l hl
    have hwj : w = j := by by_contra hn; exact hne (by rw [hx,ite_eq_right hn])
    subst w
    exact ((r.support i l en).resolve_left hn.symm).not_ge (hw.trans_eq eq.symm)
  rw [hx,ite_eq_right he] at h₀
  exact mul_ne_zero (r.pos i).ne' hi h₀.symm

include r in
theorem inverse_diag (i : D) : A⁻¹ i i = (A i i)⁻¹ := by
  have h := congrArg (fun M => M i i) (mul_nonsing_inv A r.regular)
  simp only [mul_apply,one_apply_eq] at h
  rw [sum_eq_single_of_mem i (mem_univ _)] at h
  · exact eq_inv_of_mul_eq_one_right h
  intro j _ hne
  by_cases e : A i j = 0
  · rw [e,zero_mul]
  have hv : A⁻¹ j i = 0 := by
    by_contra he
    exact ((r.support i j e).resolve_left hne.symm).not_ge
      ((r.inverse_support j i he).resolve_left hne).le
  rw [hv,mul_zero]

#print axioms inverse_diag
end OrderedRows
end ErdosWoods.Comparison.Orders.Cascade
