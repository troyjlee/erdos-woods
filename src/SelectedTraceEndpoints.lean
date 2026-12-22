import SelectedTraceContinuation

/-!
# Real endpoint sums for reflected Hurwitz values
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

namespace Pairs
open Complex
def gap (a : ℝ) := 1-2*a

def lag (a : ℝ) (N : ℕ) := (∑ n ∈ range N, (Real.log (n+1-a) - Real.log (n+a)))
    - gap a * Real.log N

def rise (a : ℝ) (N : ℕ) := ∑ n ∈ range N,
    ((1:ℝ)/(n+a) - 1/(n+1-a))

def fall (a : ℝ) (N : ℕ) := ∑ n ∈ range N,
    (Real.log (n+1-a)/(n+1-a) - Real.log (n+a)/(n+a))

def twist (s : ℂ) (x : ℝ) := -(Real.log x:ℂ) * P (-s) x

theorem power_slope {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun s => P (-s) x) (twist s x) s := by
  have h := (hasDerivAt_id' s).neg.const_cpow (c:=(x:ℂ)) (.inl (ofReal_ne_zero.mpr hx.ne'))
  convert h using 1
  · rfl
  unfold twist P
  rw [ofReal_log hx.le,Pi.neg_apply]
  ring

variable {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)

theorem P_zero (x : ℝ) : P (-(0:ℂ)) x = 1 := by simp [P]
theorem P_one (x : ℝ) : P (-(1:ℂ)) x = ↑(1/x) := by simp [P,cpow_neg_one]

include ha

theorem derivative_approx (N : ℕ) (s : ℂ) :
    deriv (approx a N) s =
      (∑ n ∈ range (N+1), (twist s (n+a) - twist s (n+1-a))) +
        (gap a:ℂ) * twist s (N+1) := by
  refine HasDerivAt.deriv ?_
  have h (n : ℕ) : HasDerivAt (pair a n) (twist s (n+a) - twist s (n+1-a)) s :=
    (power_slope (by have := ha.1; positivity : 0 < (n:ℝ)+a) s).sub
      (power_slope (by linarith [ha.2,Nat.cast_nonneg (α:=ℝ) n] : 0 < (n:ℝ)+1-a) s)
  exact (HasDerivAt.fun_sum fun n _ => h n).add
    ((power_slope (by positivity : 0 < (N:ℝ)+1) s).const_mul (gap a:ℂ))

theorem series_zero : series a 0 = (gap a:ℂ) := by
  refine tendsto_nhds_unique (approx_limit ha disc_zero) ?_
  simpa only [approx,pair,P_zero,gap,sub_self,sum_const_zero,zero_add,mul_one] using
    (tendsto_const_nhds (x:=((1-2*a:ℝ):ℂ)) (f:=(atTop:Filter ℕ)))

theorem lag_limit :
    Tendsto (fun N => (lag a N:ℂ)) atTop (𝓝 (deriv (series a) 0)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (deriv_limit ha disc_zero).congr' <| .of_forall fun N => ?_
  rw [derivative_approx ha]
  simp only [lag,twist,P_zero,mul_one,neg_sub_neg,ofReal_sub,ofReal_mul,
    ofReal_sum,Nat.cast_succ]
  ring

theorem rise_limit :
    Tendsto (fun N => (rise a N:ℂ)) atTop (𝓝 (series a 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (approx_limit ha disc_one).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.ofReal.const_mul (gap a:ℂ))
  rw [ofReal_zero,mul_zero,sub_zero] at h
  refine h.congr' <| .of_forall fun N => ?_
  simp only [approx,pair,P_one,rise,gap,ofReal_sum,ofReal_sub,add_sub_cancel_right]

theorem fall_limit :
    Tendsto (fun N => (fall a N:ℂ)) atTop (𝓝 (deriv (series a) 1)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have ht : Tendsto (fun N : ℕ => Real.log (N+1) / (N+1:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have h := (deriv_limit ha disc_one).add (ht.ofReal.const_mul (gap a:ℂ))
  rw [ofReal_zero,mul_zero,add_zero] at h
  refine h.congr' <| .of_forall fun N => ?_
  dsimp only
  rw [derivative_approx ha,fall,ofReal_sum,add_assoc]
  simp only [twist,P_one,ofReal_div,ofReal_one,ofReal_sub]
  rw [show (gap a:ℂ) * (-(Real.log (N+1):ℂ) * (1 / ((N+1:ℝ):ℂ))) +
    (gap a:ℂ) * ((Real.log (N+1):ℂ) / ((N+1:ℝ):ℂ)) = 0 by ring,add_zero]
  exact sum_congr rfl fun i _ => by ring

end Pairs
end ErdosWoods.Comparison.Orders.Trace
