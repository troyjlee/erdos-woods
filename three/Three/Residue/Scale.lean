import Three.Residue.Sizes

/-!
# The restricted scale

The site data below are Project 11's original `Sc`. We only use
the parameter class to identify the value of t. Its uniform filter
requires an additional power of 530, which the restricted scale
does not use. Compare Project 11, SitesLam2 and LamNonneg2.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

structure Window [v080436] (s : Sc) : Prop where
  size : Echo s.J (v594492 s)
  lower : v594492 s ^ 53 / 2 ≤ s.lam
  band : ∃ n : ℕ, n ≤ 190 ∧ s.lam ≤ v594492 s ^ n ∧ v594492 s ^ (4*n+3) ≤ s.J

/-- The cost of one projection. Precision is paid separately from
the four powers of the local scale. -/
def credit [v080436] (s : Sc) : ℝ := s.lam ^ 4 * v594492 s ^ 32

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem pos : 0 < v594492 s := h.size.pos
theorem one : 1 ≤ v594492 s := h.size.one
theorem big : (10 : ℝ)^6 ≤ v594492 s := le_trans (by norm_num) h.size.huge
theorem ord : 2 ≤ v594492 s := le_trans (by norm_num) h.big

theorem upper : s.lam ≤ v594492 s ^ 190 := by
  obtain ⟨n,hn,u,_⟩ := h.band
  exact u.trans (pow_le_pow_right₀ h.one hn)

theorem span : v594492 s ^ 52 ≤ s.lam := by
  refine le_trans ?_ h.lower
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), pow_succ _ 52]
  exact mul_le_mul_of_nonneg_left h.ord (pow_nonneg h.pos.le _)

theorem room {u : ℕ} (hu : u ≤ 52) : v594492 s ^ u ≤ s.lam :=
  (pow_le_pow_right₀ h.one hu).trans h.span

theorem absorb {a : ℝ} {u : ℕ} (ha : a ≤ v594492 s) (hu : u < 52) :
    a * v594492 s ^ u ≤ s.lam := by
  refine le_trans (mul_le_mul_of_nonneg_right ha (pow_nonneg h.pos.le _)) ?_
  rw [← pow_succ']
  exact h.room hu

theorem tl : v594492 s ≤ s.lam := by simpa using h.room (show 1 ≤ 52 by decide)
theorem scale : 2 ≤ s.lam := h.ord.trans h.tl
theorem positive : 0 < s.lam := h.pos.trans_le h.tl

theorem credit_pos : 0 < credit s :=
  mul_pos (pow_pos h.positive _) (pow_pos h.pos _)

theorem four_room : v594492 s ^ 3 * s.lam ^ 4 ≤ s.J := by
  obtain ⟨n,_,u,j⟩ := h.band
  have ht := h.pos
  calc
    _ ≤ v594492 s ^ 3 * (v594492 s ^ n)^4 := by have := h.positive; gcongr
    _ = v594492 s ^ (4*n+3) := by ring
    _ ≤ _ := j

theorem four : s.lam ^ 4 ≤ s.J :=
  (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one (n:=3))).trans h.four_room

/-- The residue height allowance scales linearly with the local coefficient.
This is still negligible compared with the quadratic intermediate budget. -/
theorem margin : v594492 s ^ 4 * credit s ≤ s.lam * s.J := by
  have ht := h.pos
  calc
    _ = v594492 s ^ 36 * s.lam ^ 4 := by unfold credit; ring
    _ ≤ _ := mul_le_mul (h.room (by decide)) h.four (by positivity) h.positive.le

theorem coverage {c : ℝ} (hc : c ≤ v594492 s ^ 4) : c * credit s ≤ s.lam * s.J :=
  (mul_le_mul_of_nonneg_right hc h.credit_pos.le).trans h.margin

theorem credit_bound : credit s ≤ s.lam * s.J := by
  simpa using h.coverage (one_le_pow₀ h.one)

theorem credit_mul {c : ℝ} (hc : c ≤ v594492 s) : c * s.lam ^ 4 ≤ credit s := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hc.trans (le_self_pow₀ h.one (by decide)))
    (pow_nonneg h.positive.le _)

theorem credit_floor : s.lam ^ 4 ≤ credit s := by
  simpa using h.credit_mul h.one

theorem power {n : ℕ} (hn : n ≤ 4) : s.lam ^ n ≤ s.J :=
  (pow_le_pow_right₀ (by linarith only [h.scale]) hn).trans h.four

theorem lJ : s.lam ≤ s.J := by simpa using h.power (show 1 ≤ 4 by decide)

theorem large : 2 ≤ s.J := h.scale.trans h.lJ

theorem gap {c : ℝ} {n : ℕ} (hc : c ≤ s.lam) (hn : n < 4) :
    c * s.lam ^ n ≤ s.J := by
  refine le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg h.positive.le _)) ?_
  rw [← pow_succ']
  exact h.power hn

theorem small_mass : s.lam * s.J ≤ s.J^2/1000 := by
  have hj : 1000 * s.lam ≤ s.J := by
    simpa using h.gap (show 1000 ≤ s.lam by linarith only [h.big,h.tl]) (by decide : 1 < 4)
  linarith only [mul_le_mul_of_nonneg_right hj h.size.Jpos.le]

theorem credit_small : credit s ≤ s.J^2/1000 := h.credit_bound.trans h.small_mass

theorem credit_quad : credit s ≤ s.J^2 := by linarith only [h.credit_small, sq_nonneg s.J]

theorem eta : 0 < v066965 s ∧ v066965 s < 1/4 := by
  have a := h.pos
  have b : (v594492 s)⁻¹ ≤ 1/3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by
    linarith only [h.big])
  unfold v066965
  exact ⟨by positivity, (pow_le_pow_left₀ (by positivity) b 2).trans_lt (by norm_num)⟩

theorem window : v645675.w875043 (v066965 s) s.lam :=
  v645675.w247121 h.eta.1 h.eta.2 h.positive.le

theorem cost : 0 ≤ v739766 s ∧ v739766 s ≤ s.lam := by
  have u := h.window
  have p := h.positive
  have h₁ : 1 ≤ √(v594492 s) := Real.one_le_sqrt.2 h.one
  have h₂ : 3 / √(v594492 s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (v066965 s) s.lam := by linarith only [u.w406919,h.positive]
  have h₄ : 0 ≤ v489123 (v066965 s) := by linarith only [u.w622578,u.pos]
  unfold v739766
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1 + 3) * s.lam * (1 / 4) := by
      gcongr
      · exact u.lo_le
      · linarith only [u.w433810, u.small]
    _ = s.lam := by ring

end Window
end ErdosWoods.Three.Residue
