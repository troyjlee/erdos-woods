import SelectedNullKummer

/-!
# Uniform control of the two Fourier primitives
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Sine

structure Control (f : ℕ → ℝ) : Prop where
  square : Summable (fun n => |f n| / (n:ℝ)^2)
  small : Tendsto (coeff f) atTop (𝓝 0)
  gaps : Summable (fun n => |coeff f (n+1) - coeff f n|)

theorem logs_square : Summable fun n : ℕ => |logs n| / (n:ℝ)^2 := by
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)) ?_
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop (0:ℕ)] with n hn hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(n:ℝ)^(1/2:ℝ))]
    at hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |logs n|/(n:ℝ)^2),
    show -(3/2:ℝ) = 1/2 - 2 by norm_num,rpow_sub hn',rpow_two]
  exact div_le_div_of_nonneg_right hn (by positivity)

theorem coeff_change (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hf : |f (n+1)-f n| ≤ 1/(n:ℝ)) :
    |coeff f (n+1)-coeff f n| ≤ |f n|/(n:ℝ)^2 + 1/(n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : coeff f (n+1) - coeff f n =
      -f n / (n*(n+1)) + (f (n+1)-f n) / ((n:ℝ)+1) := by
    rw [coeff,coeff,Nat.cast_add_one]
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<n*(n+1:ℝ))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1),sq,← div_div]
  exact div_le_div₀ (by positivity) hf hn' (by linarith)

theorem log_control : Control logs := by
  refine ⟨logs_square,?_,?_⟩
  · exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine Summable.of_norm_bounded_eventually_nat
    (logs_square.add (summable_one_div_nat_pow.mpr (by decide : 1 < 2))) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs,abs_abs]
  apply coeff_change logs hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [logs,logs,Nat.cast_add_one,abs_of_nonneg (sub_nonneg.mpr
    (log_le_log hp (by linarith))), ← log_div (by positivity) hp.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans (by field_simp; linarith)

theorem one_control : Control 1 := by
  have h : Summable fun n : ℕ => |(1:ℕ → ℝ) n| / (n:ℝ)^2 := by
    simp
  refine ⟨h,?_,?_⟩
  · unfold coeff
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0))
  refine Summable.of_norm_bounded_eventually_nat
    (h.add (summable_one_div_nat_pow.mpr (by decide : 1 < 2))) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs,abs_abs]
  exact coeff_change 1 hn (by simp)

namespace Sine

def sineTerm (f : ℕ → ℝ) (n : ℕ) (a : ℝ) := coeff f n * sin (angle n a)

def edge (f : ℕ → ℝ) (n : ℕ) (a : ℝ) := (coeff f (n+1)) * osc a n

theorem telescope (f : ℕ → ℝ) (a : ℝ) (N : ℕ) :
    (∑ k ∈ range (N+1), slope f k a) =
      w a * (∑ k ∈ range (N+1), sineTerm f k a) + edge f N a := by
  induction N with
  | zero => simp [slope,coeff,sineTerm,edge];ring
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ _ (n+1),ih,slope,sineTerm,edge,edge]
    linear_combination coeff f (n+1) * osc_sub a n

def target (f : ℕ → ℝ) (a : ℝ) := ∑' n, slope f n a

theorem uniform {f : ℕ → ℝ} (hf : Control f) :
    TendstoUniformly (fun n a => w a * ∑ k ∈ range (n+1), sineTerm f k a)
      (target f) atTop := by
  have h : TendstoUniformly (fun n a => ∑ k ∈ range n, slope f k a) (target f) atTop := by
    refine tendstoUniformly_tsum_nat hf.gaps fun n a => ?_
    rw [slope,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  have h0 : TendstoUniformly (edge f) (fun _ => 0) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [((hf.small.abs.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using hε)))] with n hn a
    rw [dist_zero_left,Real.norm_eq_abs,edge,abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) hn
  have h' : TendstoUniformly (fun n a => ∑ k ∈ range (n+1), slope f k a)
      (target f) atTop := fun u hu => (tendsto_add_atTop_nat 1).eventually (h u hu)
  simpa only [telescope,Pi.sub_def,add_sub_cancel_right,sub_zero] using h'.sub h0

end Sine
end ErdosWoods.Comparison.Orders.Null
