import SelectedCascadeStirling
/-! Rescaling an arbitrary quadratic Hermite packet at the penalty radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

open Jacobi

def center (m : D → ℝ) (y : D → ℂ) := fun i => (√(m i):ℂ) * y i

def weight (m : D → ℝ) (Z : Matrix D D ℂ) :=
  Matrix.of (fun i j => (√(m i):ℂ) * (√(m j):ℂ) * Z i j)

def taper (b : ℝ) (Z : Matrix D D ℂ) :=
  Matrix.of (fun i j => -Z i j / (2 * b))

def shift (b : ℝ) (m : D → ℝ) (x : D → ℂ) := fun i => x i / ((b:ℂ) * (√(m i):ℂ))

variable {b : ℝ} {m : D → ℝ} (hb : 0 < b) (hm : ∀ i, 0 < m i)

include hb hm

theorem shift_dot (x y : D → ℂ) :
    x ⬝ᵥ y = (b:ℂ) * (shift b m x ⬝ᵥ center m y) := by
  rw [dotProduct,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold shift center
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have hi : (√(m i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (hm i)).ne'
  field_simp

omit hb in
theorem shift_quad (x : D → ℂ) (Z : Matrix D D ℂ) :
    x ⬝ᵥ taper b Z *ᵥ x = -(b:ℂ)/2 * (shift b m x ⬝ᵥ weight m Z *ᵥ shift b m x) := by
  simp only [dotProduct,Matrix.mulVec,mul_sum,taper,weight,shift,Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h (l) : (√(m l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (hm l)).ne'
  have hi := h i
  have hj := h j
  field_simp

theorem shift_size {k : D → ℕ} {x : D → ℂ}
    (hx : ∀ i, ‖x i‖ = radius (m i) b (k i)) :
    b * size (shift b m x) = ∑ i, (k i:ℝ) := by

  rw [size_eq,mul_sum]
  apply sum_congr rfl
  intro i _
  have hi := hm i
  simp only [shift,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    abs_of_nonneg (sqrt_nonneg _),div_pow,hx,rad_sq hi.le hb.le,mul_pow,sq_sqrt hi.le]
  field_simp

theorem print_bound {k : D → ℕ} {x y : D → ℂ} {Z : Matrix D D ℂ} {H : ℝ}
    (hx : ∀ i, ‖x i‖ = radius (m i) b (k i)) (hh : ∀ u, test (center m y) (weight m Z) u ≤ H) :
    (x ⬝ᵥ y).re + (x ⬝ᵥ taper b Z *ᵥ x).re ≤ b * H / 2 + (∑ i, (k i:ℝ)) / 2 := by
  have h := mul_le_mul_of_nonneg_left (hh (shift b m x)) hb.le
  rw [test] at h
  rw [shift_dot hb hm x y,shift_quad hm x Z, ←shift_size hb hm hx,
    show -(b:ℂ)/2 = ((-b/2:ℝ):ℂ) by simp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

#print axioms print_bound
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
