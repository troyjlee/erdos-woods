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
  size : SizesAt 123 s.J (v594492 s)
  lower : v594492 s ^ 51 / 2 ≤ s.lam
  band : ∃ n : ℕ, n ≤ 190 ∧ 51 ≤ n ∧ s.lam ≤ v594492 s ^ n ∧
    (v594492 s ^ (3*n-29) ≤ s.J ∨ (n = 51 ∧ 10^108 * (2 * Real.log s.J + 4)^58 * v594492 s ^ 123 ≤ s.J))

def cycles (s : Sc) := 2 * Real.log s.J + 4

/-- Polylogarithmic allowance for a scalar projection. -/
def friction (s : Sc) := 2 * 10^76 * cycles s^42

def spread (s : Sc) := 3 * 10^15 * cycles s^8

def tariff (s : Sc) := spread s * friction s

def credit [v080436] (s : Sc) : ℝ := s.lam ^ 4 * (2 / v594492 s^2 * tariff s)

/-- The terminal rows are divided by λ. After this division the small
width 32t allows a separate allowance for projection back to the chosen
representative. -/
def narrow [v080436] (s : Sc) : ℝ := s.lam ^ 3 * (v594492 s ^ 18 * (10^108 * cycles s^58))

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem pos : 0 < v594492 s := h.size.pos
theorem one : 1 ≤ v594492 s := h.size.one
theorem big : (10 : ℝ)^6 ≤ v594492 s := le_trans (by norm_num) h.size.huge
theorem ord : 2 ≤ v594492 s := le_trans (by norm_num) h.big

theorem upper : s.lam ≤ v594492 s ^ 190 := by
  obtain ⟨n,hn,_,u,_⟩ := h.band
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

theorem cycle_big : 1000 ≤ cycles s := by
  unfold cycles
  linarith only [Real.log_le_log h.pos h.size.tJ, h.size.large]

theorem poly {a : ℝ} {j : ℕ} (ha : a ≤ 10^144) (hj : j ≤ 72) :
    a * cycles s ^ j ≤ v594492 s := by
  have hz := h.cycle_one
  refine le_trans ?_ h.size.window
  change _ ≤ 2 * 10 ^ 144 * cycles s ^ 72
  exact mul_le_mul (by linarith only [ha]) (pow_le_pow_right₀ hz hj)
    (pow_nonneg (by linarith) _) (by norm_num)

theorem friction_floor : 10^6 ≤ friction s := by
  unfold friction
  exact le_trans (by norm_num) (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2 * 10^76)
    (one_le_pow₀ h.cycle_one))

theorem friction_one : 1 ≤ friction s := le_trans (by norm_num) h.friction_floor

theorem friction_pos : 0 < friction s := zero_lt_one.trans_le h.friction_one

theorem friction_small : friction s ≤ v594492 s := h.poly (by norm_num) (by decide)

theorem spread_one : 1 ≤ spread s :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.cycle_one)

theorem spread_small : spread s ≤ v594492 s := h.poly (by norm_num) (by decide)

theorem tariff_one : 1 ≤ tariff s := one_le_mul_of_one_le_of_one_le h.spread_one h.friction_one

theorem tariff_pos : 0 < tariff s := zero_lt_one.trans_le h.tariff_one

theorem tariff_small : tariff s ≤ v594492 s := by
  convert h.poly (a:=6 * 10^91) (j:=50) (by norm_num) (by decide) using 1
  unfold tariff spread friction
  ring

theorem credit_pos : 0 < credit s := by
  have := h.positive
  have := h.pos
  have := h.tariff_pos
  unfold credit
  positivity

theorem narrow_floor : s.lam ^ 3 * v594492 s ^ 18 ≤ narrow s := by
  have a : 1 ≤ 10^108 * cycles s^58 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.cycle_one)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg h.pos.le _) a) (pow_nonneg h.positive.le _)

theorem narrow_pos : 0 < narrow s :=
  (mul_pos (pow_pos h.positive 3) (pow_pos h.pos 18)).trans_le h.narrow_floor

theorem cube : s.lam ^ 3 ≤ s.J * v594492 s^30 := by
  obtain ⟨n,_,_,u,j⟩ := h.band
  rcases j with j | ⟨rfl, j⟩
  · calc
      _ ≤ (v594492 s ^ n)^3 := pow_le_pow_left₀ h.positive.le u _
      _ ≤ v594492 s ^ (3*n-29) * v594492 s^30 := by
        rw [←pow_mul,←pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right j (pow_nonneg h.pos.le _)
  · have hj123 : v594492 s ^ 123 ≤ s.J := h.size.height
    calc
      _ ≤ (v594492 s ^ 51)^3 := pow_le_pow_left₀ h.positive.le u _
      _ = v594492 s ^ 123 * v594492 s^30 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hj123 (pow_nonneg h.pos.le _)

theorem parent : 108 * s.lam ^ 2 * v594492 s^21 ≤ s.J := by
  obtain ⟨n,_,hn,u,j⟩ := h.band
  have ht := h.pos
  have hl := h.positive
  rcases j with j | ⟨rfl, j⟩
  · have h108 : (108 : ℝ) ≤ v594492 s := by linarith only [h.big]
    refine le_trans ?_ j
    calc
      108 * s.lam ^ 2 * v594492 s^21 ≤ v594492 s * (v594492 s ^ n)^2 * v594492 s^21 := by gcongr
      _ ≤ _ := by
        rw [mul_right_comm, ←pow_succ', ←pow_mul, ←pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  · have hc1 : (108 : ℝ) ≤ 10^108 * (2 * Real.log s.J + 4)^58 := by
      have hz : 1 ≤ 2 * Real.log s.J + 4 := h.cycle_one
      calc (108 : ℝ) ≤ 10^108 * 1 := by norm_num
        _ ≤ 10^108 * (2 * Real.log s.J + 4)^58 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hz) (by norm_num)
    refine le_trans ?_ j
    have hu2 : s.lam ^ 2 ≤ (v594492 s ^ 51) ^ 2 := pow_le_pow_left₀ hl.le u 2
    calc 108 * s.lam ^ 2 * v594492 s^21
        ≤ (10^108 * (2 * Real.log s.J + 4)^58) * (v594492 s ^ 51)^2 * v594492 s^21 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc1 hu2 (sq_nonneg _) (le_trans (by norm_num) hc1))
            (pow_nonneg ht.le 21)
      _ = 10^108 * (2 * Real.log s.J + 4)^58 * v594492 s ^ 123 := by ring

theorem parent21 : s.lam ^ 2 * v594492 s^21 ≤ s.J := by
  have ht := h.pos
  have hl := h.positive
  exact (le_trans (by nlinarith [mul_nonneg (sq_nonneg s.lam) (pow_nonneg ht.le 21)]) h.parent)

theorem seventh : v594492 s * s.lam^7 ≤ s.J^3 := by
  have hl := h.positive
  have ht := h.pos
  have hj := h.size.Jpos
  calc
    _ = (s.lam ^ 3)^2 * (s.lam * v594492 s) := by ring
    _ ≤ (s.J * v594492 s ^ 30)^2 * (s.lam * v594492 s) := by gcongr; exact h.cube
    _ = s.J^2 * (s.lam * v594492 s^40 * v594492 s^21) := by ring
    _ ≤ s.J^2 * (s.lam * s.lam * v594492 s^21) := by gcongr; exact h.room (by decide)
    _ = s.J^2 * (s.lam^2 * v594492 s^21) := by ring
    _ ≤ s.J^2 * s.J := mul_le_mul_of_nonneg_left h.parent21 (sq_nonneg _)
    _ = _ := by ring

theorem margin : v594492 s ^ 3 * narrow s ≤ s.lam * s.J := by
  have ht := h.pos
  have hl := h.positive
  obtain ⟨n,_,hn,u,j⟩ := h.band
  rcases j with j | ⟨rfl, j⟩
  · have a : 10^108 * cycles s^58 ≤ v594492 s := h.poly (by norm_num) (by decide)
    have hp22 : s.lam ^ 2 * v594492 s ^ 22 ≤ s.J := by
      refine le_trans ?_ j
      calc s.lam ^ 2 * v594492 s ^ 22 ≤ (v594492 s ^ n)^2 * v594492 s ^ 22 := by gcongr
        _ ≤ _ := by rw [←pow_mul, ←pow_add]; exact pow_le_pow_right₀ h.one (by omega)
    calc
      _ = (v594492 s ^ 21 * (10^108 * cycles s^58)) * s.lam ^ 3 := by unfold narrow; ring
      _ ≤ (v594492 s ^ 21 * v594492 s) * s.lam ^ 3 := by gcongr
      _ = s.lam * (s.lam^2 * v594492 s^22) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp22 hl.le
  · have hj' : 10^108 * cycles s^58 * v594492 s ^ 123 ≤ s.J := j
    have hu2 : s.lam ^ 2 ≤ (v594492 s ^ 51) ^ 2 := pow_le_pow_left₀ hl.le u 2
    have hcyc : 0 ≤ 10^108 * cycles s^58 :=
      mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans h.cycle_one) 58)
    calc
      _ = s.lam * (10^108 * cycles s^58 * (s.lam ^ 2 * v594492 s ^ 21)) := by unfold narrow; ring
      _ ≤ s.lam * (10^108 * cycles s^58 * ((v594492 s ^ 51) ^ 2 * v594492 s ^ 21)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hu2 (pow_nonneg ht.le 21)) hcyc) hl.le
      _ = s.lam * (10^108 * cycles s^58 * v594492 s ^ 123) := by ring
      _ ≤ s.lam * s.J := mul_le_mul_of_nonneg_left hj' hl.le

theorem coverage {c : ℝ} (hc : c ≤ v594492 s ^ 3) : c * narrow s ≤ s.lam * s.J :=
  (mul_le_mul_of_nonneg_right hc h.narrow_pos.le).trans h.margin

theorem narrow_bound : narrow s ≤ s.lam * s.J := by
  simpa using h.coverage (one_le_pow₀ h.one)

theorem credit_mul {c : ℝ} (hc : c ≤ v594492 s) : c * s.lam ^ 3 ≤ credit s := by
  have hp := h.pos
  have lp := h.positive
  have q : c * v594492 s^2 ≤ s.lam :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by rw [←pow_succ']; exact h.room (by decide))
  rw [credit]
  have t := h.tariff_one
  field_simp
  linarith only [q,lp,le_mul_of_one_le_right lp.le t]

theorem credit_floor : s.lam ^ 3 ≤ credit s := by
  simpa using h.credit_mul h.one

theorem power {n : ℕ} (hn : n ≤ 2) : s.lam ^ n ≤ s.J := by
  refine (pow_le_pow_right₀ (by linarith only [h.scale]) hn).trans ?_
  exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.one)).trans h.parent21

theorem lJ : s.lam ≤ s.J := by simpa using h.power (show 1 ≤ 2 by decide)

theorem large : 2 ≤ s.J := h.scale.trans h.lJ

theorem gap {c : ℝ} {n : ℕ} (hc : c ≤ v594492 s) (hn : n < 3) :
    c * s.lam ^ n ≤ s.J := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (hc.trans (le_self_pow₀ h.one (by decide : 21 ≠ 0)))
    (pow_nonneg h.positive.le _)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [h.scale]) (by omega : n ≤ 2))
       (pow_nonneg h.pos.le _)).trans h.parent21)

theorem small_mass : s.lam * s.J ≤ s.J^2/1000 := by
  have hj : 1000 * s.lam ≤ s.J := by
    simpa using h.gap (show 1000 ≤ v594492 s by linarith only [h.big,h.tl]) (by decide : 1 < 3)
  linarith only [mul_le_mul_of_nonneg_right hj h.size.Jpos.le]

theorem narrow_small : narrow s ≤ s.J^2/1000 := h.narrow_bound.trans h.small_mass

theorem wide_cost : v594492 s ^ 21 * credit s ≤ s.J ^ 2 / 1000 := by
  have ht := h.pos
  have hl := h.positive
  have hJ := h.size.Jpos
  have := h.tariff_pos
  have b : 2000 * v594492 s ^ 19 * tariff s ≤ (v594492 s^21)^2 := by
    calc
      _ ≤ v594492 s * v594492 s ^ 19 * v594492 s := by
        gcongr
        · linarith only [h.big]
        · exact h.tariff_small
      _ ≤ _ := by
        rw [←pow_succ', ←pow_succ, ←pow_mul]
        exact pow_le_pow_right₀ h.one (by decide)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
  calc
    _ = s.lam ^ 4 * (2000 * v594492 s ^ 19 * tariff s) := by unfold credit; field_simp; ring
    _ ≤ s.lam ^ 4 * (v594492 s^21)^2 := by gcongr
    _ = (s.lam ^ 2 * v594492 s^21)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.parent21 _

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
