import SelectedTraceEndpoints

/-!
# Cancellation of the odd residue terms

Pair a residue with its negative. The finite transforms are precisely
the partial sums for the value and derivative of the odd zeta function
at one. Their total tends to zero by the derivative identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Pairs Real

variable {H : ℕ} [NeZero H]
def frac (r : ZMod H) := (r.val:ℝ) / H
def oddWeight (r : ZMod H) := (Z r 0).re
def slope (r : ZMod H) := (deriv (Z r) 0).re

theorem frac_mem {r : ZMod H} (hr : r ≠ 0) : frac r ∈ Set.Ioo (0:ℝ) 1 := by
  have hr' := ZMod.val_pos.mpr hr
  have hH : 0 < (H:ℝ) := by exact_mod_cast NeZero.pos H
  exact ⟨div_pos (by exact_mod_cast hr') hH,(div_lt_one hH).mpr (by exact_mod_cast r.val_lt)⟩

theorem frac_neg {r : ZMod H} (hr : r ≠ 0) : frac (-r) = 1-frac r := by
  have hH : (H:ℝ) ≠ 0 := NeZero.ne _
  simp only [frac,ZMod.neg_val,hr,↓reduceIte,Nat.cast_sub r.val_lt.le,sub_div,div_self hH]

theorem series_frac (r : ZMod H) : series (frac r) = Z r := by
  funext s
  rw [series,Z,ZMod.toAddCircle_apply,frac]

theorem oddWeight_eq {r : ZMod H} (hr : r ≠ 0) :
    oddWeight r = gap (frac r) := by
  rw [oddWeight,← series_frac,series_zero (frac_mem hr),Complex.ofReal_re]

@[simp] theorem oddWeight_zero : oddWeight (0:ZMod H) = 0 := by simp [oddWeight]
@[simp] theorem slope_zero : slope (0:ZMod H) = 0 := by
  rw [slope,show Z (0:ZMod H) = fun _ => 0 by funext s; simp]
  simp

theorem lag_residue {r : ZMod H} (hr : r ≠ 0) :
    Tendsto (lag (frac r)) atTop (𝓝 (slope r)) := by
  have h := lag_limit (frac_mem hr)
  rw [series_frac] at h
  exact Complex.continuous_re.continuousAt.tendsto.comp h

theorem slope_cast (r : ZMod H) : (slope r:ℂ) = deriv (Z r) 0 := by
  rcases eq_or_ne r 0 with e|e
  · subst r
    rw [slope_zero,show Z (0:ZMod H) = fun _ => 0 by funext s; simp]
    simp
  have h := lag_limit (frac_mem e)
  rw [series_frac] at h
  exact tendsto_nhds_unique (lag_residue e).ofReal h

theorem Z_neg (r : ZMod H) : Z (-r) = fun s => -(Z r s) := by
  funext s
  rw [Z,Z,map_neg,HurwitzZeta.hurwitzZetaOdd_neg,mul_neg]

theorem oddWeight_neg (r : ZMod H) : oddWeight (-r) = -oddWeight r := by
  rw [oddWeight,Z_neg,Complex.neg_re,oddWeight]

theorem slope_neg (r : ZMod H) : slope (-r) = -slope r := by
  simp only [slope,Z_neg,deriv.fun_neg,Complex.neg_re]

def oddTerm (H : ℕ) [NeZero H] (n : ℕ) : ℝ :=
  (H:ℝ) * (oddWeight (n:ZMod H) * (G + log n) - slope (n:ZMod H)) / n

def strip (r : ZMod H) (N : ℕ) := ∑ j ∈ range N, oddTerm H (H*j+r.val)

theorem odd_block {r : ZMod H} (hr : r ≠ 0) (j : ℕ) :
    oddTerm H (H*j+r.val) =
      (oddWeight r * (G+log H) - slope r) / (j+frac r) +
      oddWeight r * (log (j+frac r) / (j+frac r)) := by
  have he : ((H*j+r.val:ℕ):ℝ) = H * (j+frac r) := by
    push_cast
    rw [frac,mul_add,mul_div_cancel₀ _ (NeZero.ne (H:ℝ))]
  have h : 0 < (j:ℝ)+frac r := by have := (frac_mem hr).1; positivity
  rw [oddTerm,he,log_mul (NeZero.ne (H:ℝ)) h.ne',Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_mul,zero_add]
  field_simp [NeZero.ne (H:ℝ)]
  ring

theorem odd_pair {r : ZMod H} (hr : r ≠ 0) (N : ℕ) :
    strip r N + strip (-r) N =
      (oddWeight r * (G+log H) - slope r) * rise (frac r) N -
      oddWeight r * fall (frac r) N := by
  rw [strip,strip,rise,fall,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [odd_block hr,odd_block (neg_ne_zero.mpr hr),frac_neg hr,oddWeight_neg,slope_neg,
    ← add_sub_assoc]
  ring

def residual (r : ZMod H) : ℂ :=
  Z r 0 * ((G + log H : ℝ) * Z r 1 - deriv (Z r) 1) - deriv (Z r) 0 * Z r 1

theorem pair_limit (r : ZMod H) :
    Tendsto (fun N => ((strip r N + strip (-r) N:ℝ):ℂ)) atTop (𝓝 (residual r)) := by
  rcases eq_or_ne r 0 with hr|hr
  · subst r
    have hz (j : ℕ) : oddTerm H (H*j+ (0:ZMod H).val) = 0 := by simp [oddTerm]
    simp only [strip,neg_zero,hz,sum_const_zero,zero_add,Complex.ofReal_zero,residual,Z_trivial,
      mul_zero,zero_mul,sub_zero]
    exact tendsto_const_nhds
  have hu := rise_limit (frac_mem hr)
  have hv := fall_limit (frac_mem hr)
  have hz : (oddWeight r:ℂ) = Z r 0 := by
    rw [oddWeight_eq hr,← series_frac,series_zero (frac_mem hr)]
  rw [series_frac] at hu hv
  have h := (hu.const_mul ((oddWeight r * (G+log H)-slope r:ℝ):ℂ)).sub
    (hv.const_mul (oddWeight r:ℂ))
  simp only [odd_pair hr,Complex.ofReal_sub,Complex.ofReal_mul,hz,slope_cast] at h ⊢
  convert h using 2
  unfold residual
  ring

end ErdosWoods.Comparison.Orders.Trace
