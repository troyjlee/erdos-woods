import SpectralRotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entry bounds in orthonormal symmetric coordinates
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {x : E}

def back (A : Pairing E) : Pairing E := !![A 1 1,-A 0 1;-A 1 0,A 0 0]

theorem back_map {K : Type} [Field K] (σ : E →+* K) (A : Pairing E) :
    (back A).map σ = back (A.map σ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [back]

theorem back_mul (h : A.det = 1) : back A * A = 1 := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,back] <;>
    first | ring1 | linear_combination h

theorem mul_back (h : A.det = 1) : A * back A = 1 := by
  rw [← inv_eq_left_inv (back_mul h)]
  exact mul_nonsing_inv _ (by rw [h];exact isUnit_one)

variable {n : ℕ} {M : Pairing ℂ}

def sizeOfRow (i : Rows n) := Real.sqrt (n.choose i.val)

theorem size_one (i : Rows n) : 1 ≤ sizeOfRow i := by
  have hh : 1 ≤ n.choose i.val := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hh)

theorem size_pos (i : Rows n) : 0 < sizeOfRow i := zero_lt_one.trans_le (size_one i)

theorem size_sq (i : Rows n) : sizeOfRow i ^ 2 = n.choose i.val :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem normed_entry (h : M * Mᴴ = 1) (i j : Rows n) :
    ‖rho n M i j‖ * sizeOfRow i ≤ sizeOfRow j := by
  have he : rowSq (rho n M i) = 1 / (n.choose i.val:ℝ) := by
    have hh : M * Mᴴ = Matrix.diagonal (fun _ => ((1:ℝ):ℂ)) := by simp [h]
    simpa using rowSq_ortho n hh i
  have hh : ‖rho n M i j‖ ^ 2 / (n.choose j.val:ℝ) ≤ 1 / n.choose i.val := by
    rw [← he]
    exact single_le_sum (f:=fun j : Rows n => ‖rho n M i j‖^2 / (n.choose j.val:ℝ))
      (by intros; positivity) (mem_univ j)
  have hi := size_pos i
  have hj := size_pos j
  rw [← size_sq i,← size_sq j,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow] at hh
  exact le_of_sq_le_sq hh hj.le

def Moderate (n : ℕ) (M : Pairing ℂ) : Prop :=
  ∀ i j : Rows n, ‖rho n M i j‖ * sizeOfRow i < 2 * sizeOfRow j

theorem moderate_pair (h : M * Mᴴ = 1) (hd : M.det = 1) (n : ℕ) :
    Moderate n M ∧ Moderate n (back M) := by
  have h' : back M = Mᴴ :=
    (inv_eq_left_inv (back_mul hd)).symm.trans (inv_eq_right_inv h)
  have hh : back M * (back M)ᴴ = 1 := by
    rw [show (back M)ᴴ = M by rw [h',conjTranspose_conjTranspose],back_mul hd]
  exact ⟨fun i j => (normed_entry h i j).trans_lt (by linarith [size_pos j]),
    fun i j => (normed_entry hh i j).trans_lt (by linarith [size_pos j])⟩

#print axioms moderate_pair
end ErdosWoods.Comparison.Orders.Symmetric
