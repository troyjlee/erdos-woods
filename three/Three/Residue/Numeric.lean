import Three.Residue.Short
import P.M30647
import P.M82248

/-!
# The local numerical hypotheses at the two chosen widths

This is the two-coordinate form of Project 11's M30647 and M82248.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open private w439130.E.w999802.w416847 w439130.E.w999802.w594794 from P.M30647
open private w439130.E.w999802.w470457 w439130.E.w999802.w433810
  w439130.E.w999802.w000542 w439130.E.w999802.v022012 from P.M82248

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

section
variable [row : TowerRow]

theorem target_pos : 0 < target s := h.epsilon.trans_le (h.initial_lo _)

theorem target_tol : target s ≤ 1 / 1000 := (h.initial_hi _).trans h.diagonal_tol

theorem target_lam : 1000 ≤ s.lam * target s :=
  h.lam_eps.trans (mul_le_mul_of_nonneg_left (h.initial_lo _) h.positive.le)

theorem rho_eq : (rho s : ℝ) = 5 * (target s)⁻¹ ^ 2 := by
  have ep := h.target_pos
  exact Real.coe_toNNReal _ (by positivity)

theorem rho_one : 1 ≤ rho s := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, h.rho_eq]
  have hi := one_le_inv₀ h.target_pos |>.mpr (show target s ≤ 1 by linarith only [h.target_tol])
  linarith only [one_le_pow₀ (n:=2) hi]

theorem shadow_eq : shadow s = v066965 s + 2 * target s ^ 2 / 5 := by
  have ep := h.target_pos
  rw [shadow, h.rho_eq]
  field_simp

theorem shadow_range : 0 < shadow s ∧ shadow s < 1/4 := by
  have ht := h.pos
  have it : (v594492 s)⁻¹ ≤ (4:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [h.big])
  rw [h.shadow_eq]
  refine ⟨add_pos_of_pos_of_nonneg h.eta.1 (by positivity),?_⟩
  have he : v066965 s ≤ ((4:ℝ)⁻¹)^2 := pow_le_pow_left₀ (by positivity) it 2
  linarith only [he,pow_le_pow_left₀ h.target_pos.le h.target_tol 2]

/-- The logarithmic band mass has derivative at most 19/25 on [0,1/20].
We keep this bound when paying for the two nested displacements. -/
theorem shadow_gap : 2 * (v489123 (shadow s) - v489123 (v066965 s)) ≤ 1521 * target s ^ 2 / 2500 := by
  let η := v066965 s
  let η' := shadow s
  have h0 : 0 ≤ η := h.eta.1.le
  have hle : η ≤ η' := by
    unfold η η'
    rw [h.shadow_eq]; exact le_add_of_nonneg_right (by positivity)
  have h1 : η' ≤ 1/20 := by
    have ht := h.pos
    have it : (v594492 s)⁻¹ ≤ (10:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [h.big])
    have he : v066965 s ≤ ((10:ℝ)⁻¹)^2 := pow_le_pow_left₀ (by positivity) it 2
    unfold η'
    rw [h.shadow_eq]
    linarith only [he,pow_le_pow_left₀ h.target_pos.le h.target_tol 2]
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  have main : v489123 η' - v489123 η ≤ 19 / 25 * (η' - η) := by
    unfold v489123
    rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
    rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
    nlinarith only [hle,mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
      mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]
  have eq : η' = η + 2 * target s ^ 2 / 5 := h.shadow_eq
  change 2 * (v489123 η' - v489123 η) ≤ _
  linarith only [main,eq,sq_nonneg (target s)]

theorem shadow_log : 2 * v489123 (shadow s) ≤ 1 := by
  have h₁ := w439130.E.w999802.w433810 h.shadow_range.1.le
    (by linarith only [h.shadow_range.2])
  linarith only [h₁,h.shadow_range.2]

end

theorem step_size (k : ℕ) :
    2 * (s.v115716 2 10 k : ℝ) * s.J ^ 45 ≤ s.v115716 2 10 (k+1) :=
  w439130.E.w999802.w000542 (by linarith only [h.big,h.size.tJ]) k

theorem size_log : 800 * Real.log (w439130.E.w999802.size 2 s 0) ≤ v594492 s ^ 2 := by
  have h₁ := w439130.E.w999802.v022012 (n := 2) (s := s)
    (by linarith only [h.big,h.size.tJ])
  have h₂ : 0 < (w439130.E.w999802.size 2 s 0 : ℝ) := by
    unfold w439130.E.w999802.size Sc.v115716
    positivity
  have h₃ := Real.log_le_log h₂ h₁
  rw [Real.log_pow] at h₃
  have ht : 4 * 10^6 ≤ v594492 s := by linarith only [h.size.huge]
  norm_num at h₃
  nlinarith only [h₃, h.size.logJ, ht]

theorem pulse_log_size : 800 * Real.log (w439130.E.w999802.size 2 s 0) ≤ pulse s ^ 2 := by
  have h₁ := w439130.E.w999802.v022012 (n := 2) (s := s)
    (by linarith only [h.big,h.size.tJ])
  have h₂ : 0 < (w439130.E.w999802.size 2 s 0 : ℝ) := by
    unfold w439130.E.w999802.size Sc.v115716
    positivity
  have h₃ := Real.log_le_log h₂ h₁
  rw [Real.log_pow] at h₃
  have ht : 4 * 10^6 ≤ pulse s := by linarith only [h.pulse_big]
  norm_num at h₃
  nlinarith only [h₃, h.pulse_log, ht]

theorem seed_log_size : 2 * Real.log (w439130.E.w999802.size 2 s 0) ≤ 225 * pulse s := by
  have h₁ := w439130.E.w999802.v022012 (n := 2) (s := s)
    (by linarith only [h.big,h.size.tJ])
  have h₂ : 0 < (w439130.E.w999802.size 2 s 0 : ℝ) := by
    unfold w439130.E.w999802.size Sc.v115716
    positivity
  have h₃ := Real.log_le_log h₂ h₁
  rw [Real.log_pow] at h₃
  norm_num at h₃
  unfold pulse cycles
  linarith only [h₃, Real.log_nonneg (h.one.trans h.size.tJ)]

theorem numeric [TowerRow] (p : w353565 10 s.J) : w626514 p.1 2 s.w900349 (w938979 (shadow s) s.w900349) (w999028 (shadow s) s.w900349) (v594492 s) s.J ∧
    w080701.w478944 p.1 (v066965 s) s.w900349 ∧ w080701.w478944 p.1 (shadow s) s.w900349 ∧ ((p.1 : ℕ) : ℝ) ^ 2 ≤ s.v115716 2 10 1 := by
  have ht := h.big
  have w326185 := h.room (show 2 ≤ 40 by decide)
  have w513829 : 768 * s.lam ^ 2 ≤ s.J := h.gap (by linarith only [ht,h.tl]) (by decide)
  have hbase := h.base.2.2
  have w404545 : 4 ≤ v594492 s := by linarith
  have hl := h.scale
  have hJ1 : 1 ≤ s.J := by linarith only [h.large]
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, w265392⟩ := h.shadow_range
  have he : v066965 s = (v594492 s ^ 2)⁻¹ := by rw [w181769.v066965, inv_pow]
  have he0 : 0 < v066965 s := by rw [he]; positivity
  have w908112 : v066965 s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := w439130.E.w999802.w416847 hu0 w265392 hl w513829 hp1
  have w160814 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (w938979 (shadow s) s.lam : ℝ) = s.lam * (2 - shadow s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (w999028 (shadow s) s.lam : ℝ) = s.lam * (1 + shadow s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [w160814]
  refine ⟨⟨hP.w868376, ?_, ?_, ⟨?_, w404545, ?_⟩, w439130.E.w999802.w594794 hl w513829⟩, w439130.E.w999802.w416847 he0 w908112 hl w513829 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, w160814]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, w160814]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have w463900 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * v594492 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * v594492 s := by linarith [Real.log_two_lt_d9, h.size.logJ]
    calc (2 : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ 2 * (1 + 10 * v594492 s) := by gcongr
      _ ≤ v594492 s ^ 2 := by nlinarith
  · nlinarith
  · have w652714 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.v115716, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ 2 ≤ (2 * s.J    ^ 10) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ ≤ (2 * s.J ^ 10) ^ (2 + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ w652714 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.v929462 2 10 := hbase
      _ ≤ (s.v929462 2 10 : ℝ) + 2 := by linarith

end Window
end ErdosWoods.Three.Residue
