import SelectedGram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orthogonalizing the two generating forms

The lower unipotent change leaves the first row and the determinant
unchanged. The norm of the second row is then forced by the determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix

open scoped ComplexConjugate

variable (M : Pairing ℂ)

def firstSq : ℝ := ‖M 0 0‖^2 + ‖M 0 1‖^2

def projector : Pairing ℂ :=
  !![1, 0; -((M * Mᴴ) 1 0 / firstSq M), 1]

def ortho : Pairing ℂ := projector M * M

theorem firstSq_pos (h : M.det ≠ 0) : 0 < firstSq M := by
  by_cases h₀ : M 0 0 = 0
  · have h₁ : M 0 1 ≠ 0 := by
      intro e
      exact h (by simp [Matrix.det_fin_two,h₀,e])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h₁))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h₀)) (sq_nonneg _)

@[simp] theorem ortho_first (i : Fin 2) : ortho M 0 i = M 0 i := by
  rw [ortho,Matrix.mul_apply,Fin.sum_univ_two]
  simp [projector]

@[simp] theorem ortho_det : (ortho M).det = M.det := by
  rw [ortho,Matrix.det_mul]
  simp [projector]

theorem gram_first : (M * Mᴴ) 0 0 = (firstSq M:ℂ) := by
  rw [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj',Complex.mul_conj',firstSq]
  push_cast
  rfl

theorem ortho_zero (h : M.det ≠ 0) : (ortho M * Mᴴ) 1 0 = 0 := by
  have hp : (firstSq M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (firstSq_pos M h).ne'
  rw [ortho,Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_two,gram_first]
  simp [projector,div_mul_cancel₀ _ hp]

theorem ortho_cross (h : M.det ≠ 0) : (M * (ortho M)ᴴ) 0 1 = 0 := by
  have e := congrArg star (ortho_zero M h)
  rw [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at e
  exact e

theorem ortho_gram (h : M.det ≠ 0) :
    ortho M * (ortho M)ᴴ = Matrix.diagonal
      (fun i => ((![firstSq M,‖M.det‖^2 / firstSq M] i : ℝ) : ℂ)) := by
  have e₀ : (ortho M * (ortho M)ᴴ) 0 0 = (firstSq M:ℂ) := by
    rw [gram_first]
    simp [firstSq]
  have e₁ : (ortho M * (ortho M)ᴴ) 0 1 = 0 := by
    rw [← ortho_cross M h,Matrix.mul_apply,Matrix.mul_apply]
    simp only [ortho_first]
  have e₂ : (ortho M * (ortho M)ᴴ) 1 0 = 0 := by
    rw [← ortho_zero M h,Matrix.mul_apply,Matrix.mul_apply]
    simp only [conjTranspose_apply,ortho_first]
  have e₃ := Matrix.det_mul (ortho M) (ortho M)ᴴ
  rw [Matrix.det_fin_two,e₀,e₁,zero_mul,sub_zero,det_conjTranspose,ortho_det,
    Complex.star_def,Complex.mul_conj'] at e₃
  have hp : (firstSq M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (firstSq_pos M h).ne'
  have e₄ := (eq_div_iff hp).mpr ((mul_comm _ _).trans e₃)
  apply Matrix.ext; intro i j
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
    simp [e₀,e₁,e₂,e₄]
end ErdosWoods.Comparison.Orders.Symmetric
