import SpectralScale

/-!
# Restoring the original monomials in the output block

The block is recorded in a fixed coordinate system chosen before
the slot is known. The triangular factor on the left adapts the
rows separately at each slot.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {n : ℕ}

open NumberField
variable [CharZero E]

namespace Tuning
variable (T : Tuning n A)

def matrix := scaled n (rotate A T.x T.y)
def inverse := scaled n (back (rotate A T.x T.y))

omit [CharZero E] in
theorem bounds : ∀ w ∈ arch E, Filtration.Controls w T.matrix (rowBound n) ∧
    Filtration.Controls w T.inverse (rowBound n) :=
  fun w hw => ⟨scaled_control T.moderate w hw,scaled_control T.reverse w hw⟩

theorem left (hd : A.det ≠ 0) : T.inverse * T.matrix = 1 := by
  rw [inverse,matrix,scaled_mul,back_mul (rotate_det hd T.nz _),scaled_one]

theorem right (hd : A.det ≠ 0) : T.matrix * T.inverse = 1 := by
  rw [inverse,matrix,scaled_mul,mul_back (rotate_det hd T.nz _),scaled_one]

theorem det (hd : A.det ≠ 0) : T.matrix.det = 1 :=
  scaled_det (rotate_det hd T.nz _)

def restore := rho n (untrim A T.x T.y) * shrink E n

def coordinates (n : ℕ) (L : Pairing E) := stretch E n * rho n L

theorem restriction (hd : A.det ≠ 0) (L : Pairing E) :
    T.restore * T.matrix * coordinates n L = rho n (A * L) := by
  simp only [restore,matrix,coordinates,scaled,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (shrink E n),shrink_stretch,Matrix.one_mul,
    ← Matrix.mul_assoc (shrink E n),shrink_stretch,Matrix.one_mul,
    ← rho_mul,← rho_mul,rotate,← Matrix.mul_assoc (untrim A _ _) _ L,
    ← Matrix.mul_assoc (untrim A _ _) _ A,trim_recover hd T.nz,
    Matrix.one_mul]

omit [CharZero E] in
theorem upper {i j : Rows n} (h : j < i) : T.restore i j = 0 := by
  rw [restore,shrink,Matrix.mul_diagonal,triangular (show untrim A T.x T.y 0 1 = 0 from rfl) _ _ h,
    zero_mul]

omit [CharZero E] in
theorem diagonal_eq (i : Rows n) :
    T.restore i i = T.x ^ i.val * (A.det / T.x) ^ (n-i.val) * (roundSize i:E)⁻¹ := by
  rw [restore,shrink,Matrix.mul_diagonal,diagonal (show untrim A T.x T.y 0 1 = 0 from rfl)]
  rfl

theorem diagonal_ne (hd : A.det ≠ 0) (i : Rows n) : T.restore i i ≠ 0 := by
  rw [diagonal_eq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ T.nz) (pow_ne_zero _ (div_ne_zero hd T.nz)))
    (inv_ne_zero (Nat.cast_ne_zero.mpr (round_pos i).ne'))

#print axioms restriction
end Tuning
end ErdosWoods.Comparison.Orders.Symmetric
