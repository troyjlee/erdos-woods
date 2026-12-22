import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Normal convergence of paired powers near 0 and 1

Remove a telescoping first difference from each pair of Hurwitz terms.
Two applications of the mean-value bound give a summable majorant on
a disc containing both points.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Complex Metric Set
namespace Pairs

def disc := ball (1:ℂ) (3/2)
theorem disc_open : IsOpen disc := isOpen_ball
theorem disc_zero : (0:ℂ) ∈ disc := by norm_num [disc,mem_ball]
theorem disc_one : (1:ℂ) ∈ disc := mem_ball_self (by norm_num)
theorem disc_two : (2:ℂ) ∈ disc := by norm_num [disc,mem_ball,dist_eq_norm]

def P (s : ℂ) (x : ℝ) := (x:ℂ)^s

theorem first {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (P s) (s * P (s-1) x) x := by
  simpa only [P,mul_one] using!
    ((hasDerivAt_id' (x:ℂ)).cpow_const (c:=s) (ofReal_mem_slitPlane.mpr hx)).comp_ofReal

variable {s : ℂ} {m x y a : ℝ}

theorem second (hs : s ∈ disc) (hm : 1 ≤ m) (hx : m ≤ x) :
    ‖(-s)*((-s-1)*P (-s-1-1) x)‖ ≤ 10 * m^(-(3/2:ℝ)) := by
  have h : ‖s-1‖ < 3/2 := by simpa only [disc,mem_ball,dist_eq_norm] using hs
  have hr : -(1/2:ℝ) ≤ s.re := by
    have t := abs_le.mp (abs_re_le_norm (s-1))
    rw [sub_re,one_re] at t
    linarith
  have ht : ‖s‖ ≤ 5/2 := by
    have b := norm_sub_le (s-1) (-1)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at b
    linarith
  have hu : ‖-s-1‖ ≤ 7/2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_neg,norm_one]
    linarith
  rw [norm_mul,norm_neg,norm_mul,P,norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x),
    ← mul_assoc]
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (by norm_num)
  · exact (mul_le_mul ht hu (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine (Real.rpow_le_rpow_of_exponent_le (hm.trans hx) ?_).trans
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < m) hx (by norm_num))
  rw [sub_re,sub_re,neg_re,one_re]
  linarith

def D (s : ℂ) (m : ℝ) := (-s) * P (-s-1) m

theorem slope (hs : s ∈ disc) (hm : 1 ≤ m) (hx : x ∈ Icc m (m+1)) :
    ‖D s x - D s m‖ ≤ 10 * m^(-(3/2:ℝ)) := by
  have hd (u : ℝ) (hu : u ∈ Icc m (m+1)) :
      HasDerivWithinAt (D s) ((-s)*((-s-1)*P (-s-1-1) u)) (Icc m (m+1)) u :=
    ((first (by linarith [hu.1] : 0 < u) _).const_mul _).hasDerivWithinAt
  refine ((convex_Icc m (m+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ h => second hs hm h.1) (left_mem_Icc.mpr (by linarith)) hx).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem first_remainder (hs : s ∈ disc) (hm : 1 ≤ m) (hx : x ∈ Icc m (m+1))
    (hy : y ∈ Icc m (m+1)) :
    ‖P (-s) x - P (-s) y - D s m * ((x:ℂ)-y)‖ ≤ 10 * m^(-(3/2:ℝ)) := by
  let f (u : ℝ) := P (-s) u - D s m * (u:ℂ)
  have hd (u : ℝ) (hu : u ∈ Icc m (m+1)) :
      HasDerivWithinAt f (D s u - D s m) (Icc m (m+1)) u := by
    have hc : HasDerivAt (fun u : ℝ => D s m * (u:ℂ)) (D s m) u := by
      simpa only [mul_one] using ((hasDerivAt_id' (u:ℂ)).const_mul (D s m)).comp_ofReal
    exact ((first (by linarith [hu.1] : 0 < u) _).sub hc).hasDerivWithinAt
  rw [show P (-s) x - P (-s) y - D s m * ((x:ℂ)-y) = f x - f y by unfold f; ring]
  refine ((convex_Icc m (m+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ h => slope hs hm h) hy hx).trans ?_
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

def pair (a m : ℝ) (s : ℂ) := P (-s) (m+a) - P (-s) (m+1-a)

def error (a m : ℝ) (s : ℂ) :=
  pair a m s - ((1-2*a:ℝ):ℂ) * (P (-s) m - P (-s) (m+1))

theorem bound (ha : a ∈ Icc (0:ℝ) 1) (hm : 1 ≤ m) (hs : s ∈ disc) :
    ‖error a m s‖ ≤ 20 * m^(-(3/2:ℝ)) := by
  let r := fun x y : ℝ => P (-s) x - P (-s) y - D s m * ((x:ℂ)-y)
  have h : error a m s = r (m+a) (m+1-a) - ((1-2*a:ℝ):ℂ) * r m (m+1) := by
    unfold error pair r
    push_cast
    ring
  have hc : ‖((1-2*a:ℝ):ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ha.1,ha.2]
  rw [h]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  have hp : m ≤ m+1 := by linarith
  have h₁ := first_remainder hs hm
    (show m+a ∈ Icc m (m+1) by constructor <;> linarith [ha.1,ha.2])
    (show m+1-a ∈ Icc m (m+1) by constructor <;> linarith [ha.1,ha.2])
  have h₂ := first_remainder hs hm (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
  exact (add_le_add h₁ (mul_le_of_le_one_left (norm_nonneg _) hc |>.trans h₂)).trans (by linarith)

end Pairs
end ErdosWoods.Comparison.Orders.Trace
