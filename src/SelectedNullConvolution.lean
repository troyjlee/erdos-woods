import SelectedNullPrimitive
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Summing the reverse prime dilations

For the two periodic primitives, convolution by the von Mangoldt
coefficients is an absolutely convergent Fourier identity. It follows
from grouping frequencies by their product and summing over divisors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Sine ArithmeticFunction

def saw (x : ℝ) := 1/2 - Int.fract x
def kummer (x : ℝ) := phi (Int.fract x)

theorem primitive_period (f : ℕ → ℝ) (x : ℝ) (k : ℤ) :
    primitive f (x+k) = primitive f x := by
  unfold primitive
  congr 1
  refine tsum_congr fun n => ?_
  rw [wave,wave,show angle n (x + k) = angle n x + (↑(k*n:ℤ):ℝ)*(2*π) by
    unfold angle;push_cast;ring,Real.cos_add_int_mul_two_pi]

theorem shift_deriv {x z : ℝ} {f : ℕ → ℝ}
    (h : HasDerivAt (primitive f) z (Int.fract x)) : HasDerivAt (primitive f) z x := by
  have he : x + (↑(-⌊x⌋):ℝ) = Int.fract x := by simp [Int.fract,sub_eq_add_neg]
  rw [← he] at h
  simpa only [primitive_period] using (h.comp_add_const x (↑(-⌊x⌋):ℝ))

theorem kummer_deriv {x : ℝ} (hx : 0 < Int.fract x) :
    HasDerivAt (primitive logs) (kummer x) x :=
  shift_deriv (derivative_log ⟨hx,Int.fract_lt_one _⟩)

theorem saw_deriv {x : ℝ} (hx : 0 < Int.fract x) :
    HasDerivAt (primitive 1) (saw x) x :=
  shift_deriv (derivative_base ⟨hx,Int.fract_lt_one _⟩)

def discount (n : ℕ) := Λ n / (n:ℝ)^2

theorem discount_pos (n : ℕ) : 0 ≤ discount n :=
  div_nonneg vonMangoldt_nonneg (sq_nonneg _)

theorem disc_summable : Summable discount := by
  refine .of_norm_bounded logs_square fun n => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (discount_pos _),discount]
  exact div_le_div_of_nonneg_right (vonMangoldt_le_log.trans (le_abs_self _)) (sq_nonneg _)

def dilate (x : ℝ) (u : ℕ × ℕ) := discount u.1 * wave 1 u.2 (u.1*x)

theorem dilate_summable (x : ℝ) : Summable (dilate x) := by
  refine Summable.of_norm_bounded (disc_summable.mul_of_nonneg one_control.bound
    discount_pos (by intro i; show 0 ≤ |(1:ℕ → ℝ) i|/(i:ℝ)^2/(2*π); positivity)) ?_
  intro u
  rw [dilate,norm_mul,Real.norm_eq_abs,abs_of_nonneg (discount_pos _)]
  exact mul_le_mul_of_nonneg_left (wave_bound _ _ _) (discount_pos _)

theorem dilate_mul (x : ℝ) (u : ℕ × ℕ) :
    dilate x u = Λ u.1 * wave 1 (u.1*u.2) x := by
  unfold dilate discount wave angle
  simp only [Pi.one_apply,Nat.cast_mul,mul_pow]
  rw [show 2*π*(u.1*x)*u.2 = 2*π*x*(u.1*(u.2:ℝ)) by ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem dilate_fiber (x : ℝ) (n : ℕ) :
    (∑' u : (fun u : ℕ × ℕ => u.1*u.2) ⁻¹' ({n}:Set ℕ), dilate x u.val) =
      wave logs n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h (u : (fun u : ℕ × ℕ => u.1*u.2) ⁻¹' ({0}:Set ℕ)) :
        dilate x u.val = 0 := by
      rw [dilate_mul,show u.val.1*u.val.2 = 0 from u.property]
      simp [wave]
    simp [h,wave]
  rw [show (fun u : ℕ × ℕ => u.1*u.2) ⁻¹' ({n}:Set ℕ) = n.divisorsAntidiagonal by
    ext; simp [hn], Finset.tsum_subtype' _ (dilate x)]
  calc
    _ = ∑ u ∈ n.divisorsAntidiagonal, Λ u.1 * wave 1 n x :=
      sum_congr rfl fun u hu => by rw [dilate_mul,(Nat.mem_divisorsAntidiagonal.mp hu).1]
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun i _ => Λ i * wave 1 n x),
        ← sum_mul,vonMangoldt_sum]
      simp only [wave,logs,Pi.one_apply]
      ring

theorem convolution (x : ℝ) :
    HasSum (fun m : ℕ => discount m * primitive 1 (m*x)) (primitive logs x) := by
  have h := dilate_summable x
  have he : (∑' u, dilate x u) = ∑' n, wave logs n x := by
    have hf := h.hasSum.tsum_fiberwise (fun u : ℕ × ℕ => u.1*u.2)
    simp_rw [dilate_fiber] at hf
    exact hf.tsum_eq.symm
  rw [primitive,← he,h.tsum_prod]
  refine (h.prod.hasSum.div_const π).congr_fun fun m => ?_
  simp only [dilate,primitive,tsum_mul_left,mul_div_assoc]

#print axioms convolution
end ErdosWoods.Comparison.Orders.Null
