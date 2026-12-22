import SelectedOrthogonal
import OrdersPivot
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact symmetric row distances

Perform the two-row orthogonalization before taking the symmetric
power. The resulting pivot differs from the original row by higher
rows, and is orthogonal to every one of them. This identifies the
least weighted norm without any choice of a minimizing sequence.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix

variable (n : ℕ) (M : Pairing ℂ)

def rowTail (i : Rows n) : Submodule ℂ (Rows n → ℂ) :=
  Submodule.span ℂ ((rho n M) '' Set.Ioi i)

theorem ortho_mem (i : Rows n) :
    rho n (ortho M) i - rho n M i ∈ rowTail n M i := by
  let A := rho n (projector M)
  have h : projector M 0 1 = 0 := by simp [projector]
  have e : A i i = 1 := by unfold A; rw [diagonal h]; simp [projector]
  have he : rho n (ortho M) i - rho n M i =
      ∑ j ∈ univ.erase i, A i j • rho n M j := by
    funext k
    rw [sum_erase_eq_sub (mem_univ i),ortho,rho_mul,e,one_smul,Pi.sub_apply,
      Pi.sub_apply,Finset.sum_apply,Matrix.mul_apply]
    rfl
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hl|hl
  · rw [show A i j = 0 from triangular h _ _ hl,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hl,rfl⟩)

theorem ortho_form (h : M.det ≠ 0) {i : Rows n} {x : Rows n → ℂ}
    (hx : x ∈ rowTail n M i) : rowForm x (rho n (ortho M) i) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rw [rowForm_rho,triangular (ortho_cross M h) _ _ hj,zero_div]
  | zero => simp [rowForm]
  | add x y _ _ ex ey => rw [rowForm_add,ex,ey,add_zero]
  | smul a x _ ex => rw [rowForm_smul,ex,mul_zero]

/-- The squared Gram-Schmidt pivot, allowing arbitrary nonzero determinant. -/
def pivotSq (i : Rows n) : ℝ :=
  firstSq M ^ i.val * (‖M.det‖^2 / firstSq M) ^ (n-i.val) / (n.choose i.val:ℝ)

theorem ortho_sq (h : M.det ≠ 0) (i : Rows n) :
    rowSq (rho n (ortho M) i) = pivotSq n M i :=
  rowSq_ortho n (d := ![firstSq M,‖M.det‖^2 / firstSq M]) (ortho_gram M h) i

theorem pivotSq_pos (h : M.det ≠ 0) (i : Rows n) : 0 < pivotSq n M i := by
  have h₁ := firstSq_pos M h
  have h₂ := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  unfold pivotSq
  positivity

theorem pivot_sq_min (h : M.det ≠ 0) (i : Rows n) :
    IsLeast (rowSq '' {x | x - rho n M i ∈ rowTail n M i}) (pivotSq n M i) := by
  refine ⟨⟨_,ortho_mem n M i,ortho_sq n M h i⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hm : x - rho n (ortho M) i ∈ rowTail n M i := by
    simpa only [sub_sub_sub_cancel_right] using (rowTail n M i).sub_mem hx (ortho_mem n M i)
  have eq := rowSq_add (ortho_form n M h hm)
  rw [add_sub_cancel,ortho_sq n M h] at eq
  rw [eq]
  exact le_add_of_nonneg_right (rowSq_nonneg _)

end ErdosWoods.Comparison.Orders.Symmetric
