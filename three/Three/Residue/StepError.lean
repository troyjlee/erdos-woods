import Three.Residue.StepRoom

/-!
# Error propagation in the successor step

The lower shear costs at most 15ρ times the previous signal error,
the upper costs at most 30ρ, and the new signal costs at most 7ρ
before additive errors. Thus a multiplier 13ρ preserves the three
allowances in the proportions 5/4, 5/2 and 1. We remove the separate range and
height comparisons of Project 11, P.M79209. The latter
are replaced by `Window.step_room`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

theorem step_error [v080436] (k : ℕ) {P Θ ε ρ t l e : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 13 * ρ ≤ Θ)
    (hε : 0 < ε) (w911673 : 10^6 ≤ ε ^ 2 * l) (w316566 : ε ≤ 1) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (he : e = P * ε * l) :
    30 ≤ signal k * e ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * (5/4 * e))) + 2 * ρ * 6 + 1 + 1 ≤ 5/4 * (P * Θ * ε * l) ∧
    2 * (ρ * (6 * (5/2 * e) + 2 * 6) + 1) ≤ 5/2 * (P * Θ * ε * l) ∧
    ρ * (7 * (signal k * e)) + 2 * ρ * 6 + 5 ≤ signal (k+1) * (P * Θ * ε * l) ∧
    ρ * (7 * (signal k * e)) + 2 * ρ * 6 + 4 ≤ signal (k+1) * (P * Θ * ε * l) := by
  have w038255 : 1 ≤ t := le_trans (by norm_num) ht
  have w342257 : 1 ≤ t ^ 2 := one_le_pow₀ w038255
  have hP0 : 0 ≤ P := by linarith
  have w401770 : 0 ≤ ρ := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w462405 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have w026508 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) w342257
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have w239942 : 1 ≤ l := by linarith
  have w308160 : 0 ≤ l := by linarith
  have w208376 : ε ^ 2 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have w007199 : 10^6 ≤ ε * l := by
    linarith only [w342257,w911673,mul_le_mul_of_nonneg_right w208376 w308160]
  have w602220 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he
  have w471135 : 30 ≤ P * ε * l := by linarith
  have w342064 : 30 ≤ ρ * (P * ε * l) := w471135.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hgain := mul_le_mul_of_nonneg_left w471135 w401770
  have w275417 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have w515597 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ

  have w631421 := mul_le_mul_of_nonneg_right hΘ hPε
  have step := mul_le_mul_of_nonneg_right (signal_step k)
    (show 0 ≤ ρ * (P * ε * l) by positivity)
  have gain := mul_le_mul_of_nonneg_left w275417 (zero_le_one.trans (signal_bounds (k+1)).1)
  refine ⟨w471135.trans (le_mul_of_one_le_left (by positivity) (signal_bounds k).1),
    by linarith, by linarith, by linarith, by linarith,
    by linarith only [step,gain,hgain,hρ], by linarith only [step,gain,hgain,hρ]⟩

end ErdosWoods.Three.Residue
