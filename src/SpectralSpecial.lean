import SelectedDuality
import OrdersPivot
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Symmetric powers of determinant-one maps

The initial change of frames acts on an entire level or on none
of it. We can preserve its volume exactly by choosing the change
in dimension two and then taking its symmetric power.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
variable {E : Type} [Field E] (n : ℕ) {A : Pairing E}

theorem rho_lower_one (h : A 0 1 = 0) (hd : A.det = 1) : (rho n A).det = 1 := by
  have htri : (rho n A).IsUpperTriangular := fun _ _ hi => triangular h _ _ hi
  rw [det_of_isUpperTriangular htri]
  simp_rw [diagonal h]
  rw [prod_mul_distrib]
  have he : (∏ i : Rows n, A 1 1 ^ (n-i.val)) = ∏ i : Rows n, A 1 1 ^ i.val :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [Fin.val_rev]
  rw [he,← prod_mul_distrib]
  rw [det_fin_two,h,zero_mul,sub_zero] at hd
  simp_rw [← mul_pow,hd,one_pow,prod_const_one]

variable [CharZero E]

theorem rho_upper_shear (x : E) :
    (rho n !![1,x;0,1]).det = 1 := by
  let L : Pairing E := !![1,x;0,1]
  have h : Lᵀ 0 1 = 0 := rfl
  have hs (i : Rows n) : (n.choose i.val:E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  have ht : (rho n L).IsLowerTriangular := by
    intro i j hij
    have hh := rho_transpose n L i j
    rw [triangular h _ _ (show i < j from hij),mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hs i)
  rw [det_of_isLowerTriangular _ ht]
  exact prod_eq_one fun i _ => by
    have he := mul_left_cancel₀ (hs i) (rho_transpose n L i i)
    rw [diagonal h] at he
    simpa [L] using he

theorem rho_pivot_one (hd : A.det = 1) (hp : A 1 1 ≠ 0) : (rho n A).det = 1 := by
  let x := -(A 0 1 / A 1 1)
  let L : Pairing E := !![1,x;0,1]
  have ht : (L * A) 0 1 = 0 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,L,x,div_mul_cancel₀ _ hp]
  have hL : L.det = 1 := by simp [L,det_fin_two]
  have he := rho_lower_one n ht (by rw [det_mul,hL,hd,one_mul])
  rwa [rho_mul,det_mul,rho_upper_shear,one_mul] at he

theorem rho_det_one (hd : A.det = 1) : (rho n A).det = 1 := by
  by_cases hp : A 1 1 = 0
  · let L : Pairing E := !![1,0;1,1]
    have hL : L.det = 1 := by simp [L,det_fin_two]
    have ht : (L * A) 1 1 ≠ 0 := by
      have ha : A 0 1 ≠ 0 := by
        intro hz
        simp [det_fin_two,hp,hz] at hd
      simp [Matrix.mul_apply,Fin.sum_univ_two,L,hp,ha]
    have he := rho_pivot_one n (by rw [det_mul,hL,hd,one_mul]) ht
    rwa [rho_mul,det_mul,rho_lower_one n (show L 0 1 = 0 from rfl) hL,one_mul] at he
  · exact rho_pivot_one n hd hp

#print axioms rho_det_one
end ErdosWoods.Comparison.Orders.Symmetric
