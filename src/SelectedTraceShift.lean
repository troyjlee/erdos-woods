import SelectedTraceFold

/-!
# The limiting value of a folded logarithmic row
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real Pairs
variable (H : ℕ) [NeZero H]

theorem lag_all (r : ZMod H) :
    Tendsto (lag (frac r)) atTop (𝓝 (slope r)) := by
  rcases eq_or_ne r 0 with e|e
  · subst r
    have h0 (N : ℕ) : lag (frac (0:ZMod H)) N = 0 := by
      simp only [lag,frac,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,add_zero,
        gap,mul_zero,one_mul]
      have h := sum_range_sub (fun i => log (i:ℕ)) N
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,log_zero,sub_zero] at h
      exact sub_eq_zero.mpr h
    simp only [slope_zero,funext h0]
    exact tendsto_const_nhds
  exact lag_residue e

theorem folded_main (m : ℕ) {N : ℕ} (hn : 1 ≤ N) :
    (∑ j ∈ range N, (leftLog H m j - rightLog H m j)) =
    -lag (frac (m:ZMod H)) N - gap (frac (m:ZMod H)) * log N - zeroCut H m := by
  have he (j : ℕ) : leftLog H m j - rightLog H m j =
      -(log (j+1-frac (m:ZMod H)) - log (j+frac (m:ZMod H))) -
      (if j = 0 then zeroCut H m else 0) := by
    rw [leftLog_eq,rightLog_eq]
    ring
  simp_rw [he]
  simp only [sum_sub_distrib,sum_neg_distrib,sum_ite_eq',mem_range.mpr hn,↓reduceIte,lag]
  ring

def extraLog (H : ℕ) [NeZero H] (m N : ℕ) :=
  ∑ j ∈ range (2*(m/H)+1), (log (N + ((j:ℝ)+frac (m:ZMod H))) - log N)

theorem extraLog_limit (m : ℕ) : Tendsto (extraLog H m) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (range (2*(m/H)+1)) (fun j _ =>
    (tendsto_log_comp_add_sub_log ((j:ℝ)+frac (m:ZMod H))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sum_const_zero] at ht
  exact ht

theorem folded_tail (m : ℕ) {N : ℕ} (hn : 1 ≤ N) :
    (∑ j ∈ range (2*(m/H)+1), leftLog H m (N+j)) =
      ((2:ℝ)*((m/H:ℕ):ℝ)+1)*(log H + log N) + extraLog H m N := by
  have he (j : ℕ) : leftLog H m (N+j) =
      (log H + log N) + (log (N + ((j:ℝ)+frac (m:ZMod H))) - log N) := by
    rw [leftLog_eq,Nat.cast_add,add_assoc (N:ℝ)]
    simp only [show N+j ≠ 0 by omega,↓reduceIte]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

def renorm (H m N : ℕ) := shifted H m N - 2 * (m:ℝ) / H * log N

def residue (H : ℕ) [NeZero H] (m : ℕ) :=
  ((2:ℝ)*((m/H:ℕ):ℝ)+1)*log H - zeroCut H m - log m - slope (m:ZMod H)

theorem renorm_split (m : ℕ) {N : ℕ} (hn : 1 ≤ N) :
    renorm H m (N + m/H) =
      ((2:ℝ)*((m/H:ℕ):ℝ)+1)*log H - zeroCut H m - log m -
        lag (frac (m:ZMod H)) N + extraLog H m N -
        2 * (m:ℝ) / H * (log ((N:ℝ) + (m/H:ℕ)) - log N) := by
  rw [renorm,folded,folded_main H m hn,folded_tail H m hn,gap,frac_nat,carry_sub,
    Nat.cast_add]
  field_simp [NeZero.ne (H:ℝ)]
  ring

theorem renorm_limit (m : ℕ) : Tendsto (renorm H m) atTop (𝓝 (residue H m)) := by
  rw [← tendsto_add_atTop_iff_nat (m/H)]
  have h := (((lag_all H (m:ZMod H)).const_sub
    (((2:ℝ)*((m/H:ℕ):ℝ)+1)*log H - zeroCut H m - log m)).add
      (extraLog_limit H m)).sub (((tendsto_log_comp_add_sub_log (m/H:ℕ)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*(m:ℝ)/H))
  rw [mul_zero,sub_zero,add_zero] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun _ hn => (renorm_split H m hn).symm)

end ErdosWoods.Comparison.Orders.Trace
