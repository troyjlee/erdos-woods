import Three.Residue.StepRoom

/-!
# Error propagation in the successor step

These are the scalar inequalities of Project 11, P.M79209, with
the separate range and height comparisons removed. The latter
are replaced by `Window.step_room`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open private w439130.E.w999802.w264680 from P.M79209

theorem step_error {P Θ ε ρ t l σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (w911673 : t ^ 7 ≤ ε ^ 2 * l) (w732630 : 0 ≤ σ) (hσ1 : σ ≤ 1) (w042606 : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have w038255 : 1 ≤ t := le_trans (by norm_num) ht
  have w342257 : 1 ≤ t ^ 2 := one_le_pow₀ w038255
  have hP0 : 0 ≤ P := by linarith
  have w401770 : 0 ≤ ρ := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w276637 : t * ε ≤ 1 := by rw [← w042606]; nlinarith
  have w316566 : ε ≤ 1 := by nlinarith
  have w901946 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le w732630 two_ne_zero).1 (by rw [w042606]; nlinarith)
  have w462405 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have w026508 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) w342257
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have w239942 : 1 ≤ l := by linarith
  have w308160 : 0 ≤ l := by linarith
  have w208376 : ε ^ 2 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have w007199 : t ^ 6 ≤ ε * l := (pow_le_pow_right₀ w038255 (by decide : 6 ≤ 7)).trans (w911673.trans (mul_le_mul_of_nonneg_right w208376 w308160))
  have w046116 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ w038255 (by norm_num))
  have w602220 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have w471135 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have w924107 : 30 ≤ P * σ * l := w471135.trans hed
  have w977049 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have w717890 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [w042606]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right w717890 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left w471135 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    w439130.E.w999802.w264680 (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have w344415 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine w439130.E.w999802.w264680 (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left w977049 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt w401770
    have w207706 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have w457600 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have w194284 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed w401770
  have w342064 : 30 ≤ ρ * (P * ε * l) := w471135.trans (le_mul_of_one_le_left (by positivity) hρ)
  have w183049 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have w275417 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have w905907 := mul_le_mul_of_nonneg_left hs1 w401770
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have w515597 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ

  have w631421 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨w471135, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

end ErdosWoods.Three.Residue
