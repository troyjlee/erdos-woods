import P.M62188
import P.M91256
import P.M68397

/-!
# The squared discrepancy of a linear profile and its left endpoint

On the interval (a,b) the discrepancy with logarithmic density
has integral at most (b-a)^3 / (3*a). Apply this on disjoint bands
before carrying the estimate through the Gaussian construction.
The band decomposition is adapted from Project 11, M91256
(Apache License 2.0).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w080701 w478601

open private w357961.w080701.w478944.w688102 from P.M68397
open private w425019 w974417 w660117 from P.M91256

private theorem band_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ μ in a..b, μ⁻¹ * (μ - a)^2) ≤ (b - a)^3 / 3 / a := by
  have approx : ∀ μ ∈ Set.Icc a b, μ ≠ (0 : ℝ) :=
    fun _ h => (ha.trans_le h.1).ne'
  have upper : (∫ μ in a..b, a⁻¹ * (μ - a)^2) = (b - a)^3 / 3 / a := by
    rw [intervalIntegral.integral_const_mul]
    have eval : (∫ μ in a..b, (μ - a)^2) = (b - a)^3 / 3 := by
      have der : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun μ => (μ-a)^3 / 3) ((x-a)^2) x := by
        intro x _
        convert (((hasDerivAt_id' x).sub_const a).pow 3).div_const (3:ℝ) using 1
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der
        (by exact (by fun_prop : Continuous (fun μ => (μ-a)^2)).intervalIntegrable _ _)]
      ring
    rw [eval]; ring
  rw [← upper]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun μ h =>
    mul_le_mul_of_nonneg_right (inv_anti₀ ha h.1) (sq_nonneg _))
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_id.inv₀ approx).mul (by fun_prop)
  · exact (by fun_prop : Continuous (fun μ => a⁻¹ * (μ-a)^2)).intervalIntegrable _ _

variable {p : ℕ} [Fact p.Prime] {η l : ℝ}

private theorem band_bound (h : w080701.w478944 p η l) {lam : ℝ} (hl : v579514 η l ≤ lam) :
    (∫ μ, (μ - (lo η l).toNNReal)^2 * (w609296 η l μ : ℝ) ∂w099946 p) ≤
      9 / 64 * η ^ 3 * lam ^ 2 := by
  have hL : 0 < l := by linarith [h.w079641]
  have hη := h.w512593
  have hf : 0 < 1 - η/4 := by linarith [h.w173977]
  have h0 : 0 < lo η l := mul_pos hL hf
  have h1 : lo η l ≤ v579514 η l := by
    unfold lo v579514
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  have e : (fun μ => (μ - (lo η l).toNNReal)^2 * (w609296 η l μ : ℝ)) =
      (w247121 η l).indicator fun μ => (μ - lo η l)^2 := by
    funext μ
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ, Real.coe_toNNReal _ h0.le]
  rw [e, integral_indicator (s := w247121 η l) measurableSet_Ioo, w357961.w080701.w478944.w688102 h]
  refine (band_integral h0 h1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0.le.trans h1) hl 2) (by positivity))
  rw [div_le_iff₀ h0,lo,v579514]
  have g : 1 ≤ (1 + η/2)^2 * (1 - η/4) := by
    nlinarith only [hη,mul_le_mul_of_nonneg_left (by linarith [h.w173977] : η ≤ 12) (sq_nonneg η),
      mul_le_mul_of_nonneg_left (by linarith [h.w173977] : η ≤ 1) hη.le]
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ η^3*l^3 by positivity)]


theorem linear_steps {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) {lam : ℝ}
    (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) :
    w629832 p (w868153 (⋃ l ∈ Λ, w247121 η l))
      (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) ≤
        Λ.card * (9 / 64 * η ^ 3 * lam ^ 2) := by
  have parts := w425019 h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
    (f := fun μ => (w868153 (⋃ l ∈ Λ, w247121 η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) μ) ^ 2)
    (fun l hl μ hμ => by rw [w974417 h hl hμ, w585685 h.w821279 (fun l => (lo η l).toNNReal) hl hμ])
    (fun μ hμ => by simp [w660117 hμ, w119406 (fun l => (lo η l).toNNReal) hμ])
  have int : ∀ l ∈ Λ, Integrable (fun μ => (μ - (lo η l).toNNReal)^2 * (w609296 η l μ : ℝ)) (w099946 p) := by
    intro l _
    have eq : (fun μ => (μ - (lo η l).toNNReal)^2 * (w609296 η l μ : ℝ)) =
        (w247121 η l).indicator fun μ => (μ - (lo η l).toNNReal)^2 := by
      funext μ
      by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
    rw [eq,w247121, integrable_indicator_iff measurableSet_Ioo]
    exact (by fun_prop : Continuous (fun μ : ℝ => (μ - (lo η l).toNNReal)^2)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rw [w629832, funext parts, integral_finsetSum _ int]
  exact (Finset.sum_le_sum fun l hl' => band_bound (h.par l hl') (hl l hl')).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

end w357961.w560388
