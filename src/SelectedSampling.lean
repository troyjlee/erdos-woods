import SelectedOscillation
import SpectralBenchmark
import RelativeMotion

/-!
# Sampling the explicit benchmark on rational frequencies

All pivot truncations are Lipschitz, including at their corners. On
clean panels the only other terms are constant. Choosing the grid step
from an absolute tolerance controls both readings and flag displacement.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset Real
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

open OAI.NumberTheory.Transcendence.Arith Selected NumberField

theorem pivot_diff (i : ℕ) (x y : ℝ) : |pivot i x - pivot i y| ≤ |x-y| / 12 := by
  unfold pivot
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)]
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)]

variable {E : Type} [Field E] [NumberField E] (s : Size) (j : Row) (q : Ratio)
  (v : FinPlace E)

theorem reading_variation :
    Variation (Local.reading j q v).one (Local.reading j q v).two (rate q v.resPrime.val) := by
  have hr := rate_nonneg q v.resPrime.val
  refine ⟨hr,?_,?_⟩
  · intro x u w
    rw [Local.reading_one,Local.reading_one,add_sub_add_right_eq_sub,← mul_sub,
      abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left ((pivot_diff _ _ _).trans
      (div_le_self (abs_nonneg _) (by norm_num))) hr
  intro u w
  rw [Local.reading_two,Local.reading_two]
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * rate q v.resPrime.val)]
    have hm := mul_le_mul_of_nonneg_left (pivot_diff 0 u w)
      (by positivity : 0 ≤ 2 * rate q v.resPrime.val)
    nlinarith [mul_nonneg hr (abs_nonneg (u-w))]
  rw [sub_self,abs_zero]
  exact mul_nonneg hr (abs_nonneg _)

def valueAt (u : ℝ) : ℝ :=
  discounted s v.resPrime (Local.reading j q v).one (Local.reading j q v).two u

def amount : ℝ := s.layers (Local.reading j q v).one (Local.reading j q v).two

theorem valueAt_total :
    Total (base v.resPrime).lo (base v.resPrime).hi (valueAt s j q v) (amount s j q v) :=
  discounted_total _ _ _ _ (Local.profile_integrable s j v.resPrime.val
    (q.exponents v.resPrime.val))

theorem sampled_reading (extra : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |(sampled s v.resPrime extra δ).estimate (valueAt s j q v) - amount s j q v| ≤
      20 * rate q v.resPrime.val * δ :=
  (sampled_fine s _ extra hδ).discounted_error hδ.le (reading_variation j q v)
    (Local.profile_integrable s j v.resPrime.val (q.exponents v.resPrime.val))

def step (ε : ℝ) : ℝ := ε / (20 * rate q v.resPrime.val + 1)

theorem step_pos {ε : ℝ} (he : 0 < ε) : 0 < step q v ε := by
  have hr := rate_nonneg q v.resPrime.val
  unfold step
  positivity

theorem step_le {ε : ℝ} (he : 0 ≤ ε) : step q v ε ≤ ε :=
  div_le_self he (le_add_of_nonneg_left (mul_nonneg (by norm_num) (rate_nonneg _ _)))

def plan (extra : Finset ℝ) (ε : ℝ) := sampled s v.resPrime extra (step q v ε)

theorem plan_reading (extra : Finset ℝ) {ε : ℝ} (he : 0 < ε) :
    |(plan s q v extra ε).estimate (valueAt s j q v) - amount s j q v| ≤ ε := by
  have hr := rate_nonneg q v.resPrime.val
  refine (sampled_reading s j q v extra (step_pos q v he)).trans ?_
  rw [step,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem plan_flag (extra : Finset ℝ) {ε : ℝ} (he : 0 < ε) :
    |(plan s q v extra ε).estimate (fun u => u) - log v.resPrime.val| ≤ ε :=
  (sampled_flag s _ extra (step_pos q v he)).trans (step_le q v he.le)

theorem plan_ratio {extra : Finset ℝ} {ε : ℝ} (he : 0 < ε) {I : Band}
    (hI : I ∈ (plan s q v extra ε).parts) : (sample I:ℝ)/I.lo ≤ 1+ε :=
  (sampled_ratio (step_pos q v he) hI).trans (by gcongr; exact step_le q v he.le)

def sampleShift (q : Ratio) (p : Nat.Primes) (I : Band) : Relative.ShiftAt q p (sample I) :=
  Classical.choice (Relative.shiftAt_exists q p (sample_pos I).le)

end ErdosWoods.Comparison.Orders.Haar
