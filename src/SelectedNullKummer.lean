import SelectedNullSine

/-!
# A reflected Kummer series at real translates

The derivative of the odd Hurwitz function at zero can be read either
as the regularized difference of two logarithmic sums, or from the
derivative of sine zeta at one. The latter form will account for the
higher-frequency side of the contact pairing.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Complex HurwitzZeta Pairs

def phi (a : ℝ) : ℝ := -(deriv (sinZeta a) 1).re / Real.pi

theorem factor_one : factor 1 1 = 1 / (Real.pi:ℂ) := by
  simp only [factor,cpow_neg_one,Nat.cast_one,inv_one,mul_one,Gamma_one,sin_pi_div_two]
  ring

theorem direct_zeta (a : ℝ) {s : ℂ} (hs : 0 < s.re) :
    series a (1-s) = factor 1 s * (2*sinZeta a s) := by
  have h (n : ℕ) : s ≠ -n := by
    intro e
    rw [e,neg_re,natCast_re] at hs
    exact hs.not_ge (neg_nonpos.mpr (Nat.cast_nonneg _))
  simp only [series,factor,hurwitzZetaOdd_one_sub _ h,Nat.cast_one,one_cpow,mul_one]
  ring

theorem lag_phi (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (lag a) atTop (𝓝 (2*phi a + G * gap a)) := by
  have h := direct_zeta a (s:=1) (by simp)
  rw [sub_self,series_zero ha] at h
  have h₁ : HasDerivAt (fun s => series a (1-s)) (deriv (series a) (1-1) * (-1)) 1 :=
    (((differentiable_hurwitzZetaOdd a).const_mul (2:ℂ) (1-1)).hasDerivAt.comp 1
      ((hasDerivAt_id' (1:ℂ)).const_sub 1))
  have h₂ := ((factor_deriv 1).mul
    ((differentiableAt_sinZeta a 1).hasDerivAt.const_mul 2)).congr_of_eventuallyEq
      (f₁ := fun s : ℂ => series a (1-s)) (by
        filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
          (show 0 < (1:ℂ).re by simp))] with s hs using direct_zeta a hs)
  have e : deriv (series a) 0 = G * (gap a:ℂ) - 2 * factor 1 1 * deriv (sinZeta a) 1 := by
    have eq := h₁.unique h₂
    simp only [sub_self,Nat.cast_one,Real.log_one,add_zero] at eq
    linear_combination -eq - G*h
  have hc : (deriv (series a) 0).re = 2*phi a + G * gap a := by
    rw [e,factor_one]
    simp [mul_re,mul_im,one_div, ← ofReal_inv,phi]
    ring
  rw [← hc]
  exact continuous_re.continuousAt.tendsto.comp (lag_limit ha)

namespace Sine

def coeff (f : ℕ → ℝ) (n : ℕ) := f n / n

def slope (f : ℕ → ℝ) (n : ℕ) (a : ℝ) :=
  osc a n * (coeff f (n+1) - coeff f n)

def logs (n : ℕ) := Real.log n

theorem delta_deriv (a : ℝ) (n : ℕ) : HasDerivAt (delta a n) (-↑(slope logs n a)) 1 := by
  unfold delta
  rcases eq_or_ne n 0 with h|h
  · subst n
    simp only [↓reduceIte,slope,logs,coeff,Nat.cast_zero,Nat.cast_one,zero_add,
      Real.log_one,Real.log_zero,zero_div,sub_zero,mul_zero,ofReal_zero,neg_zero]
    exact hasDerivAt_const _ _
  simp only [h,↓reduceIte]
  have hu := ((power_slope (by positivity : 0 < (n:ℝ)+1) 1).sub
    (power_slope (by exact_mod_cast Nat.pos_of_ne_zero h : 0 < (n:ℝ)) 1)).const_mul (osc a n:ℂ)
  convert hu using 1
  simp only [twist,P_one,slope,coeff,logs,Nat.cast_add,Nat.cast_one,
    ofReal_sub,ofReal_mul,ofReal_div,ofReal_one]
  ring

theorem slope_limit (a : ℝ) :
    Tendsto (fun N => ∑ n ∈ range (N+1), slope logs n a) atTop
      (𝓝 (w a * (Real.pi*phi a))) := by
  have h := continuous_re.continuousAt.tendsto.comp (at_one a)
  have hw : ((w a:ℂ)*deriv (sinZeta a) 1).re = -(w a * (Real.pi * phi a)) := by
    simp [mul_re,phi,mul_div_cancel₀ _ Real.pi_ne_zero]
  simp only [hw] at h
  rw [← neg_neg (w a * _)]
  refine h.neg.congr' (.of_forall fun N => ?_)
  have hs : deriv (partialSum a N) 1 = ∑ n ∈ range (N+1), -↑(slope logs n a) :=
    (HasDerivAt.fun_sum fun n _ => delta_deriv a n).deriv
  simp only [Function.comp_apply,hs,sum_neg_distrib,← ofReal_sum,neg_re,ofReal_re,neg_neg]

theorem base_limit (a : ℝ) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => ∑ n ∈ range (N+1), slope 1 n a) atTop
      (𝓝 (w a * (Real.pi * (1/2-a)))) := by
  have he : sinZeta a 1 = ↑(Real.pi * (1/2-a)) := by
    have h := direct_zeta a (s:=1) (by simp)
    rw [sub_self,series_zero ha,factor_one] at h
    have hn := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hn] at h
    simp only [gap,ofReal_sub,ofReal_mul,ofReal_div,ofReal_one,ofReal_ofNat] at h ⊢
    linear_combination -h / 2
  have h := (M_test a).tendsto_at U_one
  rw [(continuation a).eq_of_nhds,zeta,he, ← ofReal_mul] at h
  refine (continuous_re.continuousAt.tendsto.comp h).congr' <| .of_forall fun N => ?_
  simp only [Function.comp_apply,partialSum,re_sum]
  refine sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with hn|hn
  · subst n
    simp [slope,coeff,delta]
  rw [delta,ite_eq_right hn,P_one,P_one,← ofReal_sub,← ofReal_mul,ofReal_re]
  simp [slope,coeff]

end Sine
end ErdosWoods.Comparison.Orders.Null
