import SelectedTraceEndpoints

/-!
# Sine zeta on the unit line by summation by parts

Multiply the series by twice the sine of the half angle. The resulting
cosine differences converge normally on a disc around 1, so the partial
sums and their first derivatives both converge at 1.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Complex HurwitzZeta Metric Set Pairs
namespace Sine

def w (a : ℝ) := 2 * Real.sin (Real.pi*a)

def angle (n : ℕ) (a : ℝ) := 2 * Real.pi * a * n

def osc (a : ℝ) (n : ℕ) := Real.cos (angle n a + Real.pi*a)

theorem osc_bound (a : ℝ) (n : ℕ) : ‖(osc a n:ℂ)‖ ≤ 1 := by
  rw [norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem osc_sub (a : ℝ) (n : ℕ) :
    osc a n - osc a (n+1) = w a * Real.sin (angle (n+1) a) := by
  rw [osc,osc,Real.cos_sub_cos]
  have h : (angle n a + Real.pi*a + (angle (n+1) a + Real.pi*a))/2 =
      angle (n+1) a := by unfold angle; push_cast; ring
  have h' : (angle n a + Real.pi*a - (angle (n+1) a + Real.pi*a))/2 =
      -(Real.pi*a) := by unfold angle; push_cast; ring
  rw [h,h',Real.sin_neg,w]
  ring

def U := ball (1:ℂ) (1/2)
theorem U_open : IsOpen U := isOpen_ball
theorem U_one : (1:ℂ) ∈ U := mem_ball_self (by norm_num)
theorem U_pt : (5/4:ℂ) ∈ U := by
  rw [U,mem_ball,dist_eq_norm]
  have h : (5/4:ℂ)-1 = 1/4 := by norm_num
  rw [h,norm_div,norm_one]
  norm_num

variable {s : ℂ}

theorem exponent_bounds (hs : s ∈ U) : 1/2 < s.re ∧ ‖s‖ ≤ 2 := by
  rw [U,mem_ball,dist_eq_norm] at hs
  have t := abs_le.mp (abs_re_le_norm (s-1))
  rw [sub_re,one_re] at t
  have h := norm_add_le (s-1) 1
  rw [sub_add_cancel,norm_one] at h
  constructor <;> linarith

theorem diff_bound (hs : s ∈ U) {x : ℝ} (hx : 1 ≤ x) :
    ‖P (-s) (x+1) - P (-s) x‖ ≤ 2 * x^(-(3/2:ℝ)) := by
  have hd (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      HasDerivWithinAt (P (-s)) ((-s)*P (-s-1) t) (Icc x (x+1)) t :=
    (first (by linarith [ht.1] : 0 < t) (-s)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Icc x (x+1)) :
      ‖-s * P (-s-1) t‖ ≤ 2 * x^(-(3/2:ℝ)) := by
    rw [norm_mul,norm_neg,P,norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1] : 0 < t)]
    refine mul_le_mul (exponent_bounds hs).2 ?_ (Real.rpow_nonneg (by linarith [ht.1]) _) (by norm_num)
    refine (Real.rpow_le_rpow_of_exponent_le (hx.trans ht.1) ?_).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) ht.1 (by norm_num))
    rw [sub_re,neg_re,one_re]
    linarith [(exponent_bounds hs).1]
  simpa using (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))

def delta (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then osc a 0 else osc a n * (P (-s) (n+1) - P (-s) n)

def zeta (a : ℝ) (s : ℂ) : ℂ := w a * sinZeta a s

def partialSum (a : ℝ) (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ range (N+1), delta a n s

def extended (a : ℝ) (s : ℂ) : ℂ := ∑' n, delta a n s

theorem diff_delta (a : ℝ) (n : ℕ) : Differentiable ℂ (delta a n) := by
  rcases eq_or_ne n 0 with e|e
  · simpa only [e,delta,↓reduceIte] using! (differentiable_const (𝕜:=ℂ) (c:=(osc a 0:ℂ)))
  unfold delta
  simp only [e,↓reduceIte]
  exact ((diff_pow (by positivity : 0 < (n:ℝ)+1)).sub
     (diff_pow (by exact_mod_cast Nat.pos_of_ne_zero e : 0 < (n:ℝ)))).const_mul _

theorem M_test (a : ℝ) :
    TendstoLocallyUniformlyOn (partialSum a) (extended a) atTop U := by
  have h : TendstoUniformlyOn (fun N s => ∑ n ∈ range N, delta a n s) (extended a) atTop U := by
    refine tendstoUniformlyOn_tsum_nat_eventually
      ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 2) ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn s hs
    rw [delta,ite_eq_right hn,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (osc_bound a n)).trans
      (diff_bound hs (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  exact fun u hu => (tendsto_add_atTop_nat 1).eventually (h u hu)

theorem partial_eq (a : ℝ) (N : ℕ) (s : ℂ) :
    partialSum a N s = (w a:ℂ) * ∑ n ∈ range (N+1),
      (Real.sin (angle n a):ℂ) * P (-s) n
      + (osc a N:ℂ) * P (-s) (N+1) := by
  induction N with
  | zero => simp [partialSum,delta,P,angle]
  | succ n ih =>
    rw [partialSum,sum_range_succ,← partialSum,ih,sum_range_succ _ (n+1)]
    rw [delta,ite_eq_right n.succ_ne_zero,Nat.cast_succ]
    have h := congrArg Complex.ofReal (osc_sub a n)
    rw [ofReal_sub,ofReal_mul] at h
    linear_combination P (-s) (n+1) * h

theorem direct (a : ℝ) (h : 1 < s.re) (hs : s ∈ U) : extended a s = zeta a s := by
  have hz := (hasSum_nat_sinZeta a h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun N : ℕ => (osc a N:ℂ) * P (-s) (N+1)) atTop (𝓝 0) := by
    have hd : Tendsto (fun N : ℕ => ‖P (-s) (N+1)‖) atTop (𝓝 0) := by
      simp_rw [P,fun N : ℕ => norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (N:ℝ)+1),neg_re]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (osc_bound a n)) hd
  have hu := (hz.const_mul (w a:ℂ)).add hc
  rw [add_zero] at hu
  refine tendsto_nhds_unique ((M_test a).tendsto_at hs) (hu.congr' (.of_forall fun N => ?_))
  simp only [Function.comp_apply,partial_eq,angle,P,ofReal_natCast,cpow_neg,div_eq_mul_inv]

theorem df (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (partialSum a n) U :=
  .of_forall fun _ => DifferentiableOn.fun_sum fun i _ => (diff_delta a i).differentiableOn

theorem continuation (a : ℝ) : extended a =ᶠ[𝓝 1] zeta a := by
  have h := (((M_test a).differentiableOn (df a) U_open).analyticOnNhd
    U_open).eqOn_of_preconnected_of_eventuallyEq
      ((((differentiableAt_sinZeta a).const_mul (w a:ℂ)).differentiableOn).analyticOnNhd
        U_open) (convex_ball (1:ℂ) (1/2)).isPreconnected U_pt (by
          filter_upwards [U_open.mem_nhds U_pt,continuous_re.continuousAt.eventually
            (lt_mem_nhds (show 1 < (5/4:ℂ).re by norm_num))] with s hs h using direct a h hs)
  exact h.eventuallyEq_of_mem (U_open.mem_nhds U_one)

theorem at_one (a : ℝ) : Tendsto (fun N => deriv (partialSum a N) 1)
    atTop (𝓝 ((w a:ℂ) * deriv (sinZeta a) 1)) := by
  have h := ((M_test a).deriv (df a) U_open).tendsto_at U_one
  change Tendsto _ _ (𝓝 (deriv (extended a) 1)) at h
  have hz : deriv (zeta a) 1 = (w a:ℂ) * deriv (sinZeta a) 1 :=
    ((differentiableAt_sinZeta a 1).hasDerivAt.const_mul (w a:ℂ)).deriv
  rw [(continuation a).deriv_eq,hz] at h
  exact h
end Sine
end ErdosWoods.Comparison.Orders.Null
