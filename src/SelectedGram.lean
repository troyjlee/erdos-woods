import SelectedDuality
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp

/-!
# Gram pairing on the rows of a symmetric power

The binomial metric makes the symmetric power compatible with
conjugate transpose. This also gives exact orthogonality of all rows
when the two original linear forms are orthogonal.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix

open scoped ComplexConjugate

variable {n : ℕ}

def rowForm (x y : Rows n → ℂ) : ℂ :=
  ∑ k, x k * conj (y k) / (n.choose k.val:ℂ)

def rowSq (x : Rows n → ℂ) : ℝ :=
  ∑ k, ‖x k‖ ^ 2 / (n.choose k.val:ℝ)

theorem rowSq_nonneg (x : Rows n → ℂ) : 0 ≤ rowSq x :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem rowForm_self (x : Rows n → ℂ) : rowForm x x = (rowSq x:ℂ) := by
  simp [rowForm,rowSq,Complex.mul_conj',Complex.ofReal_sum]

theorem rowForm_conj (x y : Rows n → ℂ) : conj (rowForm x y) = rowForm y x := by
  simp [rowForm,mul_comm]

theorem rowForm_add (x y z : Rows n → ℂ) :
    rowForm (x + y) z = rowForm x z + rowForm y z := by
  simp [rowForm,add_mul,add_div,sum_add_distrib]

theorem rowForm_smul (c : ℂ) (x y : Rows n → ℂ) :
    rowForm (c • x) y = c * rowForm x y := by
  simp [rowForm,mul_sum,mul_assoc,mul_div_assoc]

theorem rowSq_add {x y : Rows n → ℂ} (h : rowForm y x = 0) :
    rowSq (x+y) = rowSq x + rowSq y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← rowForm_self,rowForm_add,← rowForm_conj,← rowForm_conj (x+y) y,
    rowForm_add,rowForm_add,h,← rowForm_conj y x,h]
  simp only [map_zero,zero_add,add_zero,rowForm_self,Complex.conj_ofReal]

theorem rowForm_rho (n : ℕ) (M N : Pairing ℂ) (i j : Rows n) :
    rowForm (rho n M i) (rho n N j) = rho n (M * Nᴴ) i j / (n.choose j.val : ℂ) := by
  rw [rowForm,rho_mul,Matrix.mul_apply,div_eq_mul_inv _ (n.choose j.val:ℂ),sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have h := rho_transpose n (N.map (starRingEnd ℂ)) j k
  have h' : (n.choose j.val:ℂ) * conj (rho n N j k) =
      (n.choose k.val:ℂ) * rho n (Nᴴ) k j := by
    rw [← rho_map,Matrix.map_apply] at h
    exact h
  have hj : (n.choose j.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  have hk : (n.choose k.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  rw [← div_eq_mul_inv,div_eq_div_iff hk hj]
  linear_combination rho n M i k * h'

theorem rowForm_ortho (n : ℕ) {M : Pairing ℂ} {d : Fin 2 → ℂ}
    (h : M * Mᴴ = Matrix.diagonal d) (i j : Rows n) (hij : i ≠ j) :
    rowForm (rho n M i) (rho n M j) = 0 := by
  rw [rowForm_rho,h,rho_diag,diagonal_apply_ne _ hij,zero_div]

theorem rowSq_ortho (n : ℕ) {M : Pairing ℂ} {d : Fin 2 → ℝ}
    (h : M * Mᴴ = Matrix.diagonal (fun t => (d t:ℂ))) (i : Rows n) :
    rowSq (rho n M i) = d 0 ^ i.val * d 1 ^ (n-i.val) / (n.choose i.val:ℝ) := by
  apply Complex.ofReal_injective
  rw [← rowForm_self,rowForm_rho,h,rho_diag,diagonal_apply_eq]
  push_cast
  rfl

end ErdosWoods.Comparison.Orders.Symmetric
