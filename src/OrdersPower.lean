import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Integral symmetric powers, with descending monomial flags

Row i represents i copies of the first linear form and n-i copies of
the second. The binomial coefficients are never inverted, including at
residual characteristic dividing n!.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pairing (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Rows (n : ℕ) := Fin (n+1)
abbrev Block (R : Type*) (n : ℕ) := Matrix (Rows n) (Rows n) R

variable (n : ℕ)

def binomial (x y : R) (a j : ℕ) : R :=
  x ^ j * y ^ (a-j) * (a.choose j:R)

def rho (M : Pairing R) : Block R n := fun i l =>
  ∑ j ∈ range (i.val+1), ∑ k ∈ range (n-i.val+1),
    if j+k = l.val then
      binomial (M 0 0) (M 0 1) i.val j * binomial (M 1 0) (M 1 1) (n-i.val) k
    else 0

theorem rho_map (f : R →+* S) (M : Pairing R) :
    (rho n M).map f = rho n (M.map f) := by
  ext
  simp only [Matrix.map_apply,rho,map_sum,apply_ite f,map_mul,map_zero,binomial,
    map_pow,map_natCast]

/-- Evaluate on all homogeneous monomials. -/
theorem eval_row (M : Pairing R) (i : Rows n) (x y : R) :
    ∑ l, rho n M i l * (x^l.val * y^(n-l.val)) =
      (M 0 0*x+M 0 1*y)^i.val * (M 1 0*x+M 1 1*y)^(n-i.val) := by
  simp only [rho,sum_mul]
  rw [sum_comm,add_pow,add_pow,sum_mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  let l : Rows n := ⟨j+k, by omega⟩
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · rw [ite_eq_left (show j+k = l.val from rfl)]
    have he : n-l.val = i.val-j + (n-i.val-k) := by dsimp [l]; omega
    rw [he,pow_add,pow_add]
    unfold binomial
    ring
  · intro u _ hu
    rw [ite_eq_right (show j+k ≠ u.val from fun h => hu (Fin.ext h.symm)),zero_mul]

/-- Coefficients can be recovered over the original coefficient ring. -/
theorem recover (a : Rows n → R) (i : Rows n) :
    (∑ l, C (a l) * X^l.val).coeff i.val = a i := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Fin.val_inj]
  exact sum_ite_eq _ _ _ |>.trans (ite_eq_left (mem_univ _))

theorem by_monomials (A B : Block R n)
    (h : ∀ (f : R →+* R[X]) (i : Rows n) (x y : R[X]),
      ∑ l, A.map f i l * (x ^ l.val * y ^ (n-l.val)) =
      ∑ l, B.map f i l * (x ^ l.val * y ^ (n-l.val))) : A = B := by
  ext i j
  have he := h C i X 1
  simp only [one_pow,mul_one, Matrix.map_apply] at he
  rw [← recover n (A i) j, ← recover n (B i) j,he]

theorem rho_mul (M N : Pairing R) :
    rho n (M*N) = rho n M * rho n N := by
  apply by_monomials
  intro f i x y
  rw [rho_map,Matrix.map_mul, Matrix.map_mul,rho_map,rho_map,eval_row]
  conv_rhs =>
    arg 2
    ext l
    rw [Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum]
  simp_rw [eval_row]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem rho_diag (d : Fin 2 → R) :
    rho n (Matrix.diagonal d) =
      Matrix.diagonal (fun i => d 0 ^ i.val * d 1 ^ (n-i.val)) := by
  apply by_monomials
  intro f i x y
  rw [rho_map,eval_row]
  simp only [Matrix.map_apply,Matrix.diagonal_apply,ite_true,ite_false, Fin.zero_ne_one,
    show (1:Fin 2) ≠ 0 by decide,map_zero,zero_mul,zero_add,add_zero,apply_ite f,ite_mul,sum_ite_eq,
    mem_univ,map_mul,map_pow]
  ring

theorem rho_one : rho n (1 : Pairing R) = 1 := by
  rw [show (1:Pairing R) = diagonal (fun _ => 1) from rfl, rho_diag]
  simp

theorem rho_inv {A B : Pairing R} (e : A*B=1) : rho n A * rho n B = 1 := by
  rw [← rho_mul,e,rho_one]

#print axioms rho_mul
end ErdosWoods.Comparison.Orders.Symmetric
