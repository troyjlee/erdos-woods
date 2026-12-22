module

public import Grid.Comparison.SixBands
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real integrals with density dz/z²

The endpoints of every spectral column are positive. The affine
primitive handles both halves of each pivot and the truncated tent
for the second layer. Integrability is explicit in every comparison.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set MeasureTheory

def weightIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ z in a..b, f z / z^2

def WeightIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntervalIntegrable (fun z => f z / z^2) volume a b

variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem WeightIntegrable.of_continuousOn (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : WeightIntegrable f a b := by
  unfold WeightIntegrable
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.div (continuousOn_id.pow 2) fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'

theorem WeightIntegrable.of_continuous (ha : 0 < a) (hab : a ≤ b)
    (hf : Continuous f) : WeightIntegrable f a b :=
  .of_continuousOn ha hab hf.continuousOn

theorem WeightIntegrable.const_mul (k : ℝ) (hf : WeightIntegrable f a b) :
    WeightIntegrable (fun z => k*f z) a b := by
  unfold WeightIntegrable at *
  simp_rw [mul_div_assoc]
  exact hf.const_mul k

theorem WeightIntegrable.add (hf : WeightIntegrable f a b) (hg : WeightIntegrable g a b) :
    WeightIntegrable (fun z => f z+g z) a b := by
  unfold WeightIntegrable at *
  simp_rw [add_div]
  exact hf.add hg

theorem WeightIntegrable.sub (hf : WeightIntegrable f a b) (hg : WeightIntegrable g a b) :
    WeightIntegrable (fun z => f z-g z) a b := by
  unfold WeightIntegrable at *
  simp_rw [sub_div]
  exact hf.sub hg

theorem weightIntegral_congr (hab : a ≤ b) (eq : ∀ z ∈ Icc a b, f z = g z) :
    weightIntegral f a b = weightIntegral g a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  exact congrArg (· / z^2) (eq _ hz)

theorem weightIntegral_mono (hab : a ≤ b) (hf : WeightIntegrable f a b)
    (hg : WeightIntegrable g a b) (le : ∀ z ∈ Icc a b, f z ≤ g z) :
    weightIntegral f a b ≤ weightIntegral g a b :=
  intervalIntegral.integral_mono_on hab hf hg fun _ hz =>
    div_le_div_of_nonneg_right (le _ hz) (sq_nonneg _)

theorem weightIntegral_add (hf : WeightIntegrable f a b) (hg : WeightIntegrable g a b) :
    weightIntegral (fun z => f z+g z) a b = weightIntegral f a b + weightIntegral g a b := by
  unfold weightIntegral
  simp_rw [add_div]
  exact intervalIntegral.integral_add hf hg

theorem weightIntegral_sub (hf : WeightIntegrable f a b) (hg : WeightIntegrable g a b) :
    weightIntegral (fun z => f z-g z) a b = weightIntegral f a b - weightIntegral g a b := by
  unfold weightIntegral
  simp_rw [sub_div]
  exact intervalIntegral.integral_sub hf hg

theorem weightIntegral_const_mul (k : ℝ) (f : ℝ → ℝ) :
    weightIntegral (fun z => k*f z) a b = k*weightIntegral f a b := by
  unfold weightIntegral
  simp_rw [mul_div_assoc]
  exact intervalIntegral.integral_const_mul _ _

theorem weightIntegral_split (hf : Continuous f) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    weightIntegral f a c = weightIntegral f a b + weightIntegral f b c :=
  (intervalIntegral.integral_add_adjacent_intervals
    (WeightIntegrable.of_continuous ha hab hf)
    (WeightIntegrable.of_continuous (ha.trans_le hab) hbc hf)).symm

theorem weightIntegral_affine (ha : 0 < a) (hab : a ≤ b) (c d : ℝ) :
    weightIntegral (fun z => c + d*z) a b =
      c*(1/a-1/b) + d*log (b/a) := by
  have hint : WeightIntegrable (fun z => c+d*z) a b :=
    .of_continuous ha hab (by fun_prop)
  have deriv : ∀ x ∈ uIcc a b, HasDerivAt (fun z => d*log z - c*z⁻¹) ((c+d*x)/x^2) x := by
    rw [uIcc_of_le hab]
    intro x hx
    have px := ha.trans_le hx.1
    convert ((Real.hasDerivAt_log px.ne').const_mul d).sub
      (((hasDerivAt_id' x).inv px.ne').const_mul c) using 1
    field_simp
    ring
  unfold weightIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hint,
    log_div (ha.trans_le hab).ne' ha.ne']
  simp only [one_div]
  ring

theorem weightIntegral_const (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    weightIntegral (fun _ => c) a b = c*(1/a-1/b) := by
  simpa only [zero_mul, add_zero] using weightIntegral_affine ha hab c 0

theorem weightIntegral_vol {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    weightIntegral (fun _ => c) a b = c*(vol a b : ℝ) := by
  rw [weightIntegral_const (by exact_mod_cast ha) (by exact_mod_cast hab)]
  unfold vol
  push_cast
  rfl

end ErdosWoods.Comparison.Four.Spectral
