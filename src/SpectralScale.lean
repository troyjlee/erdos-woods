import SpectralTuning
import SpectralControls

/-!
# Integral approximations to the binomial row lengths

Rounding upwards to an integer only loses a factor of two.
Conjugation by this diagonal matrix keeps the determinant exact.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {n : ℕ}

open NumberField
variable [CharZero E]

def roundSize (i : Rows n) := ⌈sizeOfRow i⌉₊

theorem round_ge (i : Rows n) : sizeOfRow i ≤ roundSize i := Nat.le_ceil _
theorem round_le (i : Rows n) : (roundSize i:ℝ) ≤ 2 * sizeOfRow i :=
  (Nat.ceil_lt_add_one (size_pos i).le).le.trans (by linarith [size_one i])
theorem round_pos (i : Rows n) : 0 < roundSize i := by
  exact_mod_cast (size_pos i).trans_le (round_ge i)

def stretch (E : Type) [Field E] (n : ℕ) : Block E n :=
  Matrix.diagonal (fun i => (roundSize i:E))
def shrink (E : Type) [Field E] (n : ℕ) : Block E n :=
  Matrix.diagonal (fun i => (roundSize i:E)⁻¹)

theorem stretch_shrink : stretch E n * shrink E n = 1 := by
  unfold stretch shrink
  rw [diagonal_mul_diagonal]
  simp [Nat.cast_ne_zero.mpr (round_pos _).ne']

theorem shrink_stretch : shrink E n * stretch E n = 1 := by
  unfold stretch shrink
  rw [diagonal_mul_diagonal]
  simp [Nat.cast_ne_zero.mpr (round_pos _).ne']

def scaled (n : ℕ) (A : Pairing E) := stretch E n * rho n A * shrink E n

theorem scaled_mul (A B : Pairing E) :
    scaled n A * scaled n B = scaled n (A*B) := by
  simp only [scaled,rho_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (shrink E n),shrink_stretch,Matrix.one_mul]

theorem scaled_one : scaled n (1 : Pairing E) = 1 := by
  rw [scaled,rho_one,Matrix.mul_one,stretch_shrink]

theorem scaled_det (hd : A.det = 1) : (scaled n A).det = 1 := by
  rw [scaled,det_mul,det_mul,rho_det_one n hd,mul_one,← det_mul,stretch_shrink,det_one]

def arch (E : Type) [Field E] : Set (AbsoluteValue E ℝ) :=
  Set.range (fun σ : E →+* ℂ => (InfinitePlace.mk σ).val)

omit [CharZero E] in
theorem entry (σ : E →+* ℂ) (h : Moderate n (A.map σ)) (i j : Rows n) :
    ‖σ (scaled n A i j)‖ ≤ 4 := by
  have hh := h i j
  rw [← rho_map,Matrix.map_apply] at hh
  rw [scaled,shrink,stretch,Matrix.mul_diagonal,Matrix.diagonal_mul,map_mul,map_mul,
    map_inv₀,map_natCast,map_natCast,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
    Complex.norm_natCast,← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast round_pos j)]
  calc
    _ ≤ 2 * sizeOfRow i * ‖σ (rho n A i j)‖ :=
      mul_le_mul_of_nonneg_right (round_le _) (norm_nonneg _)
    _ ≤ _ := by linarith [round_ge j]

def rowBound (n : ℕ) : ℝ := (n+1:ℝ)*4

omit [CharZero E] in
theorem scaled_control (h : ∀ σ : E →+* ℂ, Moderate n (A.map σ)) :
    ∀ w ∈ arch E, Filtration.Controls w (scaled n A) (rowBound n) := by
  rintro _ ⟨σ,rfl⟩
  constructor
  · unfold rowBound
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro i
    change (∑ j, ‖σ (scaled n A i j)‖) ≤ rowBound n
    simpa [Rows,rowBound] using sum_le_sum (s:=univ) (fun j _ => entry σ (h σ) i j)

#print axioms scaled_control
end ErdosWoods.Comparison.Orders.Symmetric
