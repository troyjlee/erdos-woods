import SelectedNullConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating a periodic derivative against reciprocal frequency

The primitive need not be differentiable at a grid point. The function
`flux` is continuous on positive frequencies there, and, in each open
cell, differentiates to the prescribed reciprocal-weighted derivative.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open MeasureTheory Set

def flux (f : ℝ → ℝ) (x : ℝ) := f x / x^2 + ∫ t in (1:ℝ)..x, 2*f t / t^3

variable {f g : ℝ → ℝ} {a b c C : ℝ}

theorem weight_cont (hf : Continuous f) :
    ContinuousOn (fun t => 2*f t / t^3) (Ioi (0:ℝ)) :=
  (continuousOn_const.mul hf.continuousOn).div (continuousOn_id.pow _)
    fun _ hx => pow_ne_zero _ (ne_of_gt hx)

theorem uIcc_subset_Ioi (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi (0:ℝ) :=
  fun _ hx => (lt_min ha hb).trans_le hx.1

theorem weight_int (hf : Continuous f) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => 2*f t / t^3) volume a b :=
  ((weight_cont hf).mono (uIcc_subset_Ioi ha hb)).intervalIntegrable

theorem flux_cont (hf : Continuous f) : ContinuousOn (flux f) (Ioi (0:ℝ)) := by
  intro x hx
  have ht := intervalIntegral.integral_hasDerivAt_right (weight_int hf one_pos hx)
    ((weight_cont hf).stronglyMeasurableAtFilter isOpen_Ioi _ hx)
    ((weight_cont hf).continuousAt (isOpen_Ioi.mem_nhds hx))
  exact ((hf.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt hx))).add
    ht.continuousAt).continuousWithinAt

theorem flux_deriv (hf : Continuous f) (ha : 0 < a)
    (h : HasDerivAt f c a) : HasDerivAt (flux f) (c / a^2) a := by
  have ht := intervalIntegral.integral_hasDerivAt_right (weight_int hf one_pos ha)
    ((weight_cont hf).stronglyMeasurableAtFilter isOpen_Ioi _ ha)
    ((weight_cont hf).continuousAt (isOpen_Ioi.mem_nhds ha))
  convert (h.div ((hasDerivAt_id' a).pow 2) (pow_ne_zero 2 ha.ne')).add ht using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

def increment (f : ℝ → ℝ) (a b : ℝ) := flux f b - flux f a

theorem increment_eq (hf : Continuous f) (ha : 0 < a) (hb : 0 < b) :
    increment f a b = f b / b^2 - f a / a^2 + ∫ t in a..b, 2*f t / t^3 := by
  rw [increment,flux,flux,← intervalIntegral.integral_interval_sub_left
    (weight_int hf one_pos hb) (weight_int hf one_pos ha)]
  ring

theorem increment_smul (f : ℝ → ℝ) (c a b : ℝ) :
    increment (fun x => c * f x) a b = c * increment f a b := by
  have he (t : ℝ) : 2 * (c * f t) / t^3 = c * (2 * f t / t^3) := by ring
  simp only [increment,flux,he,intervalIntegral.integral_const_mul]
  ring

theorem increment_sub (hf : Continuous f) (hg : Continuous g) (ha : 0 < a) (hb : 0 < b) :
    increment (fun x => f x - g x) a b = increment f a b - increment g a b := by
  have he (t : ℝ) : 2 * (f t - g t) / t^3 = 2*f t/t^3 - 2*g t/t^3 := by ring
  change increment (f - g) a b = _
  rw [increment_eq (hf.sub hg) ha hb,increment_eq hf ha hb,increment_eq hg ha hb]
  simp only [Pi.sub_apply,he,intervalIntegral.integral_sub
    (weight_int hf ha hb) (weight_int hg ha hb)]
  ring

theorem recip_deriv (ha : 0 < a) (c : ℝ) :
    HasDerivAt (fun x : ℝ => -c / x^2) (2*c/a^3) a := by
  convert (hasDerivAt_const a (-c)).div ((hasDerivAt_id' a).pow 2) (pow_ne_zero 2 ha.ne')
    using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

theorem increment_bound (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x, |f x| ≤ C) : |increment f a b| ≤ 2 * C / a^2 := by
  have hb := ha.trans_le hab
  have he : (∫ t in a..b, 2*C/t^3) = C/a^2 - C/b^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun x => -C / x^2) (fun _ hu => recip_deriv (uIcc_subset_Ioi ha hb hu) C)
      (weight_int (continuous_const (y:=C)) ha hb)]
    ring
  have hi : |∫ t in a..b, 2*f t/t^3| ≤ C/a^2 - C/b^2 := by
    rw [← Real.norm_eq_abs,←he]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _
      (weight_int (continuous_const (y:=C)) ha hb)
    refine .of_forall fun x hx => ?_
    have hx' := ha.trans hx.1
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0<x^3)]
    gcongr
    exact h x
  rw [increment_eq hf ha hb]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hi).trans ?_)
  rw [abs_div,abs_div,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (sq_nonneg a)]
  rw [mul_div_assoc]
  linarith only [div_le_div_of_nonneg_right (h a) (sq_nonneg a),
    div_le_div_of_nonneg_right (h b) (sq_nonneg b)]



theorem increment_sum {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hf : Continuous f) (hF : ∀ n, Continuous (F n)) (hM : Summable M)
    (hk : ∀ n x, |F n x| ≤ M n) (hs : ∀ x, HasSum (fun n => F n x) (f x))
    (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n => increment (F n) a b) (increment f a b) := by
  have hi : HasSum (fun n => ∫ x in a..b, 2 * F n x / x^3)
      (∫ x in a..b, 2 * f x / x^3) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=fun n x => 2 * F n x / x^3) (fun n x => 2 * M n / x^3)
      (fun n => ?_) (fun n => .of_forall fun x hx => ?_)
      (.of_forall fun x _ => (hM.mul_left 2).div_const (x^3)) ?_
      (.of_forall fun x _ => ((hs x).mul_left 2).div_const (x^3))
    · exact ((weight_cont (hF n)).mono (uIoc_subset_uIcc.trans
        (uIcc_subset_Ioi ha hb))).aestronglyMeasurable measurableSet_uIoc
    · have hx' : 0 < x := uIcc_subset_Ioi ha hb (uIoc_subset_uIcc hx)
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos two_pos,abs_of_pos (by positivity : 0<x^3)]
      gcongr
      exact hk n x
    · simp only [tsum_div_const,tsum_mul_left]
      exact weight_int (continuous_const (y:=∑' n, M n)) ha hb
  simp only [increment_eq hf ha hb,fun n => increment_eq (hF n) ha hb]
  exact (((hs b).div_const _).sub ((hs a).div_const _)).add hi

theorem weighted_reverse (x : ℝ → ℝ) (hx : Continuous x) (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ => discount n * increment (fun t => primitive 1 (n*x t)) a b)
      (increment (fun t => primitive Sine.logs (x t)) a b) := by
  obtain ⟨C,hC⟩ := one_control.bounded
  simp_rw [← increment_smul]
  refine increment_sum (log_control.cont.comp hx)
    (fun n => continuous_const.mul (one_control.cont.comp (continuous_const.mul hx)))
    (disc_summable.mul_right C) (fun n t => ?_) (fun t => convolution (x t)) ha hb
  rw [abs_mul,abs_of_nonneg (discount_pos _)]
  exact mul_le_mul_of_nonneg_left (hC _) (discount_pos _)

theorem flux_cont_on (hf : Continuous f) (ha : 0 < a) :
    ContinuousOn (flux f) (Icc a b) :=
  (flux_cont hf).mono (fun _ hx => ha.trans_le hx.1)

theorem increment_affine (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f c x) :
    increment f a b = c * (1/a - 1/b) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp [increment]
  have h1 (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun x => -c/x) (c/x^2) x := by
    convert (hasDerivAt_const x (-c)).div (hasDerivAt_id' x) (ha.trans hx.1).ne' using 1
    ring
  have hc : ContinuousOn (fun x => -c/x) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun _ hx => (ha.trans_le hx.1).ne'
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun x => flux f x - (-c/x)) (fun _ => 0)
    hab ((flux_cont_on hf ha).sub hc) (fun x hx => by
      simpa only [sub_self] using! (flux_deriv hf (ha.trans hx.1) (hd x hx)).sub (h1 x hx))
  rw [eq_div_iff (sub_pos.mpr hab).ne',zero_mul] at he
  unfold increment
  linear_combination -he

#print axioms weighted_reverse
end ErdosWoods.Comparison.Orders.Null
