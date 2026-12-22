import SpectralSpecial
import SelectedPivotLog

/-!
# A triangular change to a determinant-one orthonormal pair
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {x : E}

def trim (A : Pairing E) (x y : E) : Pairing E :=
  !![x⁻¹,0;y,x/A.det]

def untrim (A : Pairing E) (x y : E) : Pairing E :=
  !![x,0;-(A.det*y),A.det/x]

def rotate (A : Pairing E) (x y : E) := trim A x y * A

theorem trim_recover (hd : A.det ≠ 0) (hx : x ≠ 0) (y : E) :
    untrim A x y * trim A x y = 1 := by
  rw [trim,untrim,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hx,hd]
  field_simp
  ring

theorem rotate_det (hd : A.det ≠ 0) (hx : x ≠ 0) (y : E) : (rotate A x y).det = 1 := by
  rw [rotate,det_mul,trim,det_fin_two]
  change (x⁻¹ * (x/A.det) - 0*y) * A.det = 1
  rw [zero_mul,sub_zero]
  field_simp

theorem rotate_map {K : Type} [Field K] (σ : E →+* K) (A : Pairing E) (x y : E) :
    (rotate A x y).map σ = rotate (A.map σ) (σ x) (σ y) := by
  rw [rotate,rotate,← σ.mapMatrix_apply,map_mul,σ.mapMatrix_apply,σ.mapMatrix_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trim,det_fin_two]

variable (M : Pairing ℂ)

def root : ℝ := Real.sqrt (firstSq M)
def shift : ℂ := root M / M.det * projector M 1 0

theorem root_pos (hd : M.det ≠ 0) : 0 < root M := Real.sqrt_pos.mpr (firstSq_pos M hd)

theorem trim_goal :
    trim M (root M) (shift M) =
      Matrix.diagonal ![(root M:ℂ)⁻¹,root M/M.det] * projector M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trim,diagonal_mul,projector,shift]

theorem ideal (hd : M.det ≠ 0) :
    rotate M (root M) (shift M) * (rotate M (root M) (shift M))ᴴ = 1 := by
  unfold rotate
  rw [trim_goal,Matrix.mul_assoc _ (projector M),
    show projector M * M = ortho M from rfl,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (ortho M),ortho_gram M hd,diagonal_conjTranspose,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  have hp := root_pos M hd
  have hh : root M ^ 2 = firstSq M := Real.sq_sqrt (firstSq_pos M hd).le
  have hr : (root M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hd' : conj M.det ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hd
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq,one_apply_eq]
    fin_cases i
    · simp [← hh]
      field_simp
    · simp [← hh]
      rw [← Complex.mul_conj']
      field_simp
  · rw [diagonal_apply_ne _ hij,one_apply_ne hij]

#print axioms ideal
end ErdosWoods.Comparison.Orders.Symmetric
