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

def slopeCost [v080436] (s : Sc) : ℝ :=
  (1 + 100 / (v594492 s)) * lo (v066965 s) s.lam * v489123 (v066965 s)

structure Window [v080436] (s : Sc) : Prop where
  size : Iris s.J (v594492 s)
  lower : v594492 s ^ 51 / 2 ≤ s.lam
  band : ∃ n : ℕ, n ≤ 190 ∧ s.lam ≤ v594492 s ^ n ∧ v594492 s ^ (3*n) ≤ s.J

/-- The cost of one projection. Precision is paid separately from
the four powers of the local scale. -/
def credit [v080436] (s : Sc) : ℝ := s.lam ^ 4 * (2 * v594492 s ^ 25)

def cycles (s : Sc) := 2 * Real.log s.J + 4

/-- The terminal rows are divided by λ. After this division the small
width 32t allows a separate allowance for projection back to the chosen
representative. -/
def narrow [v080436] (s : Sc) : ℝ := s.lam ^ 3 * (v594492 s ^ 45 * (10^32 * cycles s^8))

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

theorem span : v594492 s ^ 50 ≤ s.lam := by
  refine le_trans ?_ h.lower
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), pow_succ _ 50]
  exact mul_le_mul_of_nonneg_left h.ord (pow_nonneg h.pos.le _)

theorem room {u : ℕ} (hu : u ≤ 50) : v594492 s ^ u ≤ s.lam :=
  (pow_le_pow_right₀ h.one hu).trans h.span

theorem absorb {a : ℝ} {u : ℕ} (ha : a ≤ v594492 s) (hu : u < 50) :
    a * v594492 s ^ u ≤ s.lam := by
  refine le_trans (mul_le_mul_of_nonneg_right ha (pow_nonneg h.pos.le _)) ?_
  rw [← pow_succ']
  exact h.room hu

theorem tl : v594492 s ≤ s.lam := by simpa using h.room (show 1 ≤ 50 by decide)
theorem scale : 2 ≤ s.lam := h.ord.trans h.tl
theorem positive : 0 < s.lam := h.pos.trans_le h.tl

theorem cycle_one : 1 ≤ cycles s := by
  unfold cycles
  linarith only [Real.log_nonneg (h.one.trans h.size.tJ)]

theorem credit_pos : 0 < credit s := by
  have := h.positive
  have := h.pos
  unfold credit
  positivity

theorem narrow_floor : s.lam ^ 3 * v594492 s ^ 45 ≤ narrow s := by
  have a : 1 ≤ 10^32 * cycles s^8 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.cycle_one)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg h.pos.le _) a) (pow_nonneg h.positive.le _)

theorem narrow_pos : 0 < narrow s :=
  (mul_pos (pow_pos h.positive 3) (pow_pos h.pos 45)).trans_le h.narrow_floor

theorem cube : s.lam ^ 3 ≤ s.J := by
  obtain ⟨n,_,u,j⟩ := h.band
  rw [mul_comm, pow_mul] at j
  exact (pow_le_pow_left₀ h.positive.le u 3).trans j

theorem margin : v594492 s ^ 4 * narrow s ≤ s.lam * s.J := by
  have ht := h.pos
  have a : 10^32 * cycles s^8 ≤ v594492 s := by
    refine le_trans ?_ h.size.window
    change _ ≤ 2 * 10 ^ 144 * cycles s ^ 72
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h.cycle_one (by decide)) (by positivity) (by norm_num)
  calc
    _ = (v594492 s ^ 49 * (10^32 * cycles s^8)) * s.lam ^ 3 := by unfold narrow; ring
    _ ≤ _ := mul_le_mul (by rw [mul_comm]; exact h.absorb a (by decide)) h.cube
      (pow_nonneg h.positive.le _) h.positive.le

theorem coverage {c : ℝ} (hc : c ≤ v594492 s ^ 4) : c * narrow s ≤ s.lam * s.J :=
  (mul_le_mul_of_nonneg_right hc h.narrow_pos.le).trans h.margin

theorem narrow_bound : narrow s ≤ s.lam * s.J := by
  simpa using h.coverage (one_le_pow₀ h.one)

theorem credit_mul {c : ℝ} (hc : c ≤ v594492 s) : c * s.lam ^ 4 ≤ credit s := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((hc.trans (le_self_pow₀ h.one (by decide))).trans
      (le_mul_of_one_le_left (pow_nonneg h.pos.le _) (by norm_num)))
    (pow_nonneg h.positive.le _)

theorem credit_floor : s.lam ^ 4 ≤ credit s := by
  simpa using h.credit_mul h.one

theorem power {n : ℕ} (hn : n ≤ 3) : s.lam ^ n ≤ s.J :=
  (pow_le_pow_right₀ (by linarith only [h.scale]) hn).trans h.cube

theorem lJ : s.lam ≤ s.J := by simpa using h.power (show 1 ≤ 3 by decide)

theorem large : 2 ≤ s.J := h.scale.trans h.lJ

theorem gap {c : ℝ} {n : ℕ} (hc : c ≤ s.lam) (hn : n < 3) :
    c * s.lam ^ n ≤ s.J := by
  refine le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg h.positive.le _)) ?_
  rw [← pow_succ']
  exact h.power hn

theorem small_mass : s.lam * s.J ≤ s.J^2/1000 := by
  have hj : 1000 * s.lam ≤ s.J := by
    simpa using h.gap (show 1000 ≤ s.lam by linarith only [h.big,h.tl]) (by decide : 1 < 3)
  linarith only [mul_le_mul_of_nonneg_right hj h.size.Jpos.le]

theorem narrow_small : narrow s ≤ s.J^2/1000 := h.narrow_bound.trans h.small_mass

theorem wide_cost : v594492 s ^ 21 * credit s ≤ s.J ^ 2 / 1000 := by
  have ht := h.pos
  have hl := h.positive
  have hJ := h.size.Jpos
  have b : (2000 * v594492 s ^ 46) * s.lam ≤ s.J :=
    (mul_le_mul_of_nonneg_right (h.absorb (by linarith only [h.big]) (by decide))
      hl.le).trans ((sq _).symm.le.trans (h.power (by decide)))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
  calc
    _ = s.lam ^ 3 * ((2000 * v594492 s ^ 46) * s.lam) := by unfold credit; ring
    _ ≤ s.J * s.J := mul_le_mul h.cube b (by positivity) hJ.le
    _ = _ := (sq _).symm

theorem funded {c : ℝ} (hc : c ≤ v594492 s ^ 21) : c * credit s ≤ s.J^2/1000 :=
  (mul_le_mul_of_nonneg_right hc h.credit_pos.le).trans h.wide_cost

theorem credit_small : credit s ≤ s.J^2/1000 := by
  simpa using h.funded (one_le_pow₀ h.one)

theorem credit_quad : credit s ≤ s.J^2 := by linarith only [h.credit_small, sq_nonneg s.J]

theorem eta : 0 < v066965 s ∧ v066965 s < 1/4 := by
  have a := h.pos
  have b : (v594492 s)⁻¹ ≤ 1/3 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by
    linarith only [h.big])
  unfold v066965
  exact ⟨by positivity, (pow_le_pow_left₀ (by positivity) b 2).trans_lt (by norm_num)⟩

theorem window : v645675.w875043 (v066965 s) s.lam :=
  v645675.w247121 h.eta.1 h.eta.2 h.positive.le

theorem cost : 0 ≤ slopeCost s ∧ slopeCost s ≤ s.lam := by
  have u := h.window
  have p := h.positive
  have h₁ := h.pos
  have h₂ : 100 / (v594492 s) ≤ 3 := by rw [div_le_iff₀ h₁];linarith only [h.big]
  have h₃ : 0 ≤ lo (v066965 s) s.lam := by linarith only [u.w406919,h.positive]
  have h₄ : 0 ≤ v489123 (v066965 s) := by linarith only [u.w622578,u.pos]
  unfold slopeCost
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1 + 3) * s.lam * (1 / 4) := by
      gcongr
      · exact u.lo_le
      · linarith only [u.w433810, u.small]
    _ = s.lam := by ring

end Window
end ErdosWoods.Three.Residue
