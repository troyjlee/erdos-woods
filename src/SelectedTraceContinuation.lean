import SelectedTraceFourier
import SelectedTracePairs

/-!
# A locally uniform Hurwitz approximation including both derivatives

A single endpoint correction to a paired partial sum suffices. It can
be differentiated on the same disc used for analytic continuation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Complex HurwitzZeta
namespace Pairs

def term (a : ℝ) (n : ℕ) (s : ℂ) :=
  if n = 0 then pair a 0 s + ((1-2*a:ℝ):ℂ) else error a n s

def regular (a : ℝ) (s : ℂ) := ∑' n, term a n s

def series (a : ℝ) (s : ℂ) := 2 * hurwitzZetaOdd a s

def approx (a : ℝ) (N : ℕ) (s : ℂ) :=
  (∑ n ∈ range (N+1), pair a n s) +
    ((1-2*a:ℝ):ℂ) * P (-s) (N+1)

variable {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)

theorem partial_eq (a : ℝ) (N : ℕ) :
    (fun s => ∑ n ∈ range (N+1), term a n s) = approx a N := by
  funext s
  induction N with
  | zero =>
    simp [term,approx,P]
  | succ n ih =>
    rw [sum_range_succ,ih,term]
    simp only [n.succ_ne_zero,↓reduceIte,error]
    rw [approx,approx,sum_range_succ _ (n+1)]
    simp only [Nat.cast_succ]
    ring

theorem diff_pow {x : ℝ} (hx : 0 < x) : Differentiable ℂ (fun s => P (-s) x) := by
  intro s
  exact ((hasDerivAt_id' s).neg.const_cpow (c:=(x:ℂ)) (.inl
    (ofReal_ne_zero.mpr hx.ne'))).differentiableAt

include ha

theorem diff_pair (n : ℕ) : Differentiable ℂ (pair a n) :=
  (diff_pow (by have := ha.1; positivity : 0 < (n:ℝ)+a)).sub
    (diff_pow (by linarith [ha.2,Nat.cast_nonneg (α:=ℝ) n] : 0 < (n:ℝ)+1-a))

theorem diff_term (n : ℕ) : Differentiable ℂ (term a n) := by
  unfold term
  rcases eq_or_ne n 0 with h|h
  · subst n
    simpa [term] using (diff_pair ha 0).add_const ((1-2*a:ℝ):ℂ)
  simp only [h,↓reduceIte,error]
  exact (diff_pair ha n).sub (((diff_pow (by exact_mod_cast Nat.pos_of_ne_zero h :
    0 < (n:ℝ))).sub (diff_pow (by positivity : 0 < (n:ℝ)+1))).const_mul _)

theorem local_uniform :
    TendstoLocallyUniformlyOn (fun t s => ∑ n ∈ t, term a n s) (regular a) atTop disc := by
  refine (tendstoUniformlyOn_tsum_of_cofinite_eventually
    ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 20) ?_).tendstoLocallyUniformlyOn
  filter_upwards [eventually_cofinite_ne 0] with n hn s hs
  simp only [term,hn,↓reduceIte]
  exact bound ⟨ha.1.le,ha.2.le⟩ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs

theorem partial_limit {s : ℂ} (hs : s ∈ disc) :
    Tendsto (fun N => approx a N s) atTop (𝓝 (regular a s)) := by
  simp_rw [← partial_eq]
  exact ((local_uniform ha).tendsto_at hs).comp
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))

theorem regular_eq {s : ℂ} (hs : s ∈ disc) (h : 1 < s.re) : regular a s = series a s := by
  have ht : HasSum (fun n : ℕ => pair a n s) (series a s) := by
    refine ((hasSum_nat_hurwitzZetaOdd_of_mem_Icc ⟨ha.1.le,ha.2.le⟩ h).mul_left 2).congr_fun ?_
    intro n
    simp only [pair,P,ofReal_sub,ofReal_add,ofReal_one,ofReal_natCast,cpow_neg,one_div]
    ring
  have hc : Tendsto (fun N : ℕ => P (-s) (N+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [P,fun N : ℕ => norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (N:ℝ)+1),neg_re]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hy := (ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    (hc.const_mul ((1-2*a:ℝ):ℂ))
  rw [mul_zero,add_zero] at hy
  exact tendsto_nhds_unique (partial_limit ha hs) hy

theorem df :
    ∀ᶠ t : Finset ℕ in atTop, DifferentiableOn ℂ (fun s => ∑ n ∈ t, term a n s) disc :=
  .of_forall fun _ => DifferentiableOn.fun_sum fun i _ => (diff_term ha i).differentiableOn

theorem continuation : Set.EqOn (regular a) (series a) disc := by
  refine (((local_uniform ha).differentiableOn (df ha) disc_open).analyticOnNhd
    disc_open).eqOn_of_preconnected_of_eventuallyEq
      ((((differentiable_hurwitzZetaOdd a).const_mul (2:ℂ)).differentiableOn).analyticOnNhd
        disc_open) (convex_ball (1:ℂ) (3/2)).isPreconnected disc_two ?_
  filter_upwards [disc_open.mem_nhds disc_two,continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with s hs h using regular_eq ha hs h

theorem approx_limit {s : ℂ} (hs : s ∈ disc) :
    Tendsto (fun N => approx a N s) atTop (𝓝 (series a s)) := by
  rw [← continuation ha hs]
  exact partial_limit ha hs

theorem deriv_limit {s : ℂ} (hs : s ∈ disc) :
    Tendsto (fun N => deriv (approx a N) s) atTop (𝓝 (deriv (series a) s)) := by
  have e : regular a =ᶠ[𝓝 s] series a :=
    by filter_upwards [disc_open.mem_nhds hs] with _ h using continuation ha h
  rw [← e.deriv_eq]
  simp_rw [← partial_eq]
  exact (((local_uniform ha).deriv (df ha) disc_open).tendsto_at hs).comp
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))

end Pairs
end ErdosWoods.Comparison.Orders.Trace
