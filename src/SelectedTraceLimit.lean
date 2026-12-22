import SelectedTraceHarmonics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The completed trace tends to zero

Stirling's constant and the harmonic constant both enter, with opposite
signs to the two terms of the real archimedean normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real Stirling
variable (H : ℕ) [NeZero H]

theorem harm_limit : Tendsto (fun n => harm n - log n) atTop (𝓝 eulerMascheroniConstant) := by
  simpa only [harm,rows,harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using tendsto_harmonic_sub_log

theorem log_over : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem const_over (a : ℝ) : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop a

theorem limit_zero {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, |f n| ≤ g n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    (squeeze_zero' (.of_forall fun n => abs_nonneg _) hf hg)

theorem log_cycles {n : ℕ} (hn : 1 ≤ n) :
    log (H*n:ℕ) = log H + log n := by
  rw [Nat.cast_mul,log_mul (NeZero.ne _) (by positivity)]

theorem harm_bound {n : ℕ} (hn : 1 ≤ n) :
    |harm (H*n) - harm n - log H| ≤ 1/(n:ℝ) := by
  simpa only [log_cycles H hn,add_sub_cancel_right] using
    harm_error hn (Nat.le_mul_of_pos_left n (NeZero.pos H))

theorem mass_limit :
    Tendsto (fun n => harm (H*n) - harm n) atTop (𝓝 (log H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop 1).mono fun _ hn => harm_bound H hn) (const_over 1)

theorem harmonic_rate :
    Tendsto (fun n : ℕ => log n * (harm (H*n) - harm n - log H)) atTop (𝓝 0) := by
  refine limit_zero log_over ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_mul,abs_of_nonneg (log_natCast_nonneg n)]
  exact (mul_le_mul_of_nonneg_left (harm_bound H hn) (log_natCast_nonneg n)).trans
    (by rw [mul_one_div])

theorem weighted_limit :
    Tendsto (fun n => 2*(logHarm (H*n)-logHarm n) -
      ((log (H*n:ℕ))^2 - (log n)^2)) atTop (𝓝 0) := by
  have ht := (log_over.const_mul 2).add (const_over (2*log H+2))
  rw [mul_zero,zero_add] at ht
  refine limit_zero ht ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (logHarm_error hn (Nat.le_mul_of_pos_left n (NeZero.pos H))).trans ?_
  rw [log_cycles H hn]
  apply le_of_eq
  ring

def normal (H N : ℕ) : ℝ :=
  2 * length H N + log H - G * (H-1) - (H-1)*log N

theorem normal_stirling {N : ℕ} (hn : 1 ≤ N) :
    normal H N = 2 * (H * log (stirlingSeq N) - log (stirlingSeq (H*N))) +
      (H-1) * (log 2 - G) := by
  have hh := NeZero.pos H
  have hm : (H:ℝ) ≠ 0 := NeZero.ne _
  have hN : (N:ℝ) ≠ 0 := by positivity
  rw [normal,length_eq,log_stirlingSeq_formula,log_stirlingSeq_formula]
  simp only [fac,Nat.cast_mul,log_div hN (exp_pos _).ne',log_div (mul_ne_zero hm hN) (exp_pos _).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) hN,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero hm hN),log_mul hm hN]
  ring

theorem normal_limit :
    Tendsto (normal H) atTop (𝓝 (-(H-1:ℝ) * eulerMascheroniConstant)) := by
  have h := tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos_of_pos pi_pos).ne'
  have ht := (((h.const_mul (H:ℝ)).sub (h.comp (cycles H))).const_mul 2).add_const
    ((H-1:ℝ)*(log 2-G))
  convert ht.congr' ((eventually_ge_atTop 1).mono fun _ hn => (normal_stirling H hn).symm)
    using 2
  rw [log_sqrt pi_pos.le,G,log_mul (by norm_num : (2:ℝ) ≠ 0) pi_pos.ne']
  ring

theorem remainder_limit : Tendsto (remainder H) atTop (𝓝 0) := by
  have ht := ((normal_limit H).mul (mass_limit H)).add
    ((((harmonic_rate H).add ((harm_limit.comp (cycles H)).const_mul (log H))).sub
      (weighted_limit H)).const_mul (H-1:ℝ))
  have he : -(H-1:ℝ) * eulerMascheroniConstant * log H +
      (H-1:ℝ)*(0 + log H * eulerMascheroniConstant - 0) = 0 := by ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply,remainder,normal,log_cycles H hn]
  ring

theorem restored_limit : Tendsto (restored H) atTop (𝓝 0) := by
  rw [show restored H = _ from funext (balance H)]
  simpa only [zero_add] using (odd_limit H).add (remainder_limit H)

#print axioms restored_limit
end ErdosWoods.Comparison.Orders.Trace
