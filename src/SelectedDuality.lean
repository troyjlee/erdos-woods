import OrdersPower

/-!
# Transposing a symmetric power

The binomial weights appear by evaluating the pure row of a matrix
product in two orders. All the identities hold over any commutative
ring, including before one divides by the binomial factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset Matrix

open Polynomial

variable {R : Type*} [CommRing R] (n : ℕ)

theorem rho_pure (M : Pairing R) (l : Rows n) :
    rho n M 0 l = M 1 0 ^ l.val * M 1 1 ^ (n-l.val) * (n.choose l.val:R) := by
  simp only [rho,Fin.val_zero,Nat.zero_add,sum_range_one,Nat.sub_zero]
  rw [sum_eq_single_of_mem l.val (mem_range.mpr l.isLt)]
  · simp [binomial]
  · intro k _ h
    simp [h]

/-- Symmetric-power transposition with the two binomial normalizations. -/
theorem rho_transpose (M : Pairing R) (i l : Rows n) :
    (n.choose i.val : R) * rho n M i l = (n.choose l.val : R) * rho n Mᵀ l i := by
  let U : Pairing R[X] := fun _ j => if j = 0 then X else 1
  have h : (∑ j : Rows n, C ((n.choose j.val : R) * rho n M j l) * X ^ j.val) =
      ∑ j : Rows n, C ((n.choose l.val : R) * rho n Mᵀ l j) * X ^ j.val := by
    calc
      _ = (rho n U * rho n (M.map C)) 0 l := by
        rw [Matrix.mul_apply,← rho_map]
        refine sum_congr rfl fun j _ => ?_
        rw [rho_pure,Matrix.map_apply,map_mul,map_natCast]
        simp [U]
        ring
      _ = (n.choose l.val:R[X]) *
          ∑ j, rho n (Mᵀ.map C) l j * (X ^ j.val * (1:R[X]) ^ (n-j.val)) := by
        rw [← rho_mul,rho_pure,eval_row]
        rw [Matrix.mul_apply,Matrix.mul_apply]
        simp only [U,Fin.sum_univ_two,ite_true,ite_false,
          show (1:Fin 2) ≠ 0 by decide,transpose_apply,Matrix.map_apply,one_mul,mul_one]
        ring
      _ = _ := by
        rw [← rho_map,mul_sum]
        simp only [Matrix.map_apply,one_pow,mul_one,map_mul,map_natCast,mul_assoc]
  exact (recover n (fun j => (n.choose j.val:R) * rho n M j l) i).symm.trans
    ((congrArg (fun p : R[X] => p.coeff i.val) h).trans
      (recover n (fun j => (n.choose l.val:R) * rho n Mᵀ l j) i))

end ErdosWoods.Comparison.Orders.Symmetric
