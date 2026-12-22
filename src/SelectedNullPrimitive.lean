import SelectedNullControl

/-!
# The periodic primitive of the Kummer series

The cosine primitive is absolutely convergent everywhere. On each
interval between integers the sine series for its derivative converges
locally uniformly, by the estimate for the cosine differences.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Sine

def wave (f : ℕ → ℝ) (n : ℕ) (x : ℝ) := -(f n / (n:ℝ)^2) * cos (angle n x) / (2*π)

def primitive (f : ℕ → ℝ) (x : ℝ) := (∑' n, wave f n x) / π

variable {f : ℕ → ℝ}

theorem Control.bound (hf : Control f) :
    Summable fun n : ℕ => (|f n| / (n:ℝ)^2) / (2*π) :=
  hf.square.div_const _

theorem wave_bound (f : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ‖wave f n x‖ ≤ (|f n| / (n:ℝ)^2) / (2*π) := by
  rw [wave,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_div,
    abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_pos (by positivity : (0:ℝ)<2*π)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    (by positivity)

theorem Control.summable (hf : Control f) (x : ℝ) : Summable fun n => wave f n x :=
  .of_norm_bounded hf.bound (fun n => wave_bound _ n x)

theorem Control.cont (hf : Control f) : Continuous (primitive f) :=
  (continuous_tsum (fun i => by unfold wave angle; fun_prop)
    hf.bound (wave_bound f)).div_const _

theorem Control.bounded (hf : Control f) : ∃ C : ℝ, ∀ x, |primitive f x| ≤ C := by
  refine ⟨(∑' n : ℕ, (|f n| / (n:ℝ)^2) / (2*π)) / π,fun x => ?_⟩
  rw [primitive,abs_div,abs_of_pos pi_pos,← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (tsum_of_norm_bounded hf.bound.hasSum (fun n => wave_bound _ n x)) pi_pos.le

theorem wave_deriv (f : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wave f n) (sineTerm f n x) x := by
  have h := (((hasDerivAt_id' x).const_mul (2*π)).mul_const (n:ℝ)).cos
  convert ((h.const_mul (-(f n / (n:ℝ)^2))).div_const (2*π)) using 1
  · rfl
  unfold sineTerm coeff angle
  by_cases hn : n = 0
  · simp [hn]
  field_simp

theorem Control.at (hf : Control f) {x : ℝ} (hx : 0 < w x) :
    HasDerivAt (primitive f) (target f x / w x / π) x := by
  let d := w x / 2
  let V := {a : ℝ | d < w a}
  have hd : 0 < d := half_pos hx
  have ho : IsOpen V := isOpen_lt continuous_const (by unfold w;fun_prop)
  have hxV : x ∈ V := half_lt_self hx
  have hu : TendstoUniformlyOn (fun n a => ∑ j ∈ range (n+1), sineTerm f j a)
      (fun a => target f a / w a) atTop V := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (uniform hf) _ (mul_pos hd hε)] with n hn a ha
    have hw : d < w a := ha
    have hp := hd.trans hw
    have he := hn a
    rw [Real.dist_eq] at he ⊢
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm ε]
    exact he.trans (mul_lt_mul_of_pos_right hw hε)
  refine (hasDerivAt_of_tendstoUniformlyOn (f:=fun n a => ∑ j ∈ range (n+1),wave f j a)
    (g:=fun a => ∑' j,wave f j a) ho hu ?_ ?_ hxV).div_const _
  · exact .of_forall fun n a _ => HasDerivAt.fun_sum fun j _ => wave_deriv _ _ _
  exact fun a _ => (hf.summable a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem w_pos {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : 0 < w x :=
  mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (mul_lt_of_lt_one_right pi_pos hx.2))

theorem slope_eq (hf : Control f) {x z : ℝ}
    (h : Tendsto (fun N => ∑ n ∈ range (N+1), slope f n x) atTop (𝓝 z)) :
    target f x = z := by
  have ht : Summable fun n => slope f n x := by
    refine .of_norm_bounded hf.gaps fun n => ?_
    rw [Sine.slope,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  exact tendsto_nhds_unique (ht.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) h

theorem derivative_log {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (primitive logs) (phi x) x := by
  have h := log_control.at (w_pos hx)
  rw [slope_eq log_control (slope_limit x),mul_div_cancel_left₀ _ (w_pos hx).ne',
    mul_div_cancel_left₀ _ pi_ne_zero] at h
  exact h

theorem derivative_base {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (primitive 1) (1/2-x) x := by
  have h := one_control.at (w_pos hx)
  rw [slope_eq one_control (base_limit x hx),mul_div_cancel_left₀ _ (w_pos hx).ne',
    mul_div_cancel_left₀ _ pi_ne_zero] at h
  exact h

end ErdosWoods.Comparison.Orders.Null
