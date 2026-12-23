import Three.Residue.Sampling
import Three.Residue.IntervalScale

/-!
# Error tradeoff in finite group sampling

A single estimate applies if μ times the input range is at most
the window width. We will take μ to be either 1 or λ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def fine (μ : ℝ) : ℝ := 1 / (1000 * μ)
def loss (μ : ℝ) : ℝ := 1 / (100 * μ)

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem trade {μ R : ℝ} (hm : 1 ≤ μ) (hr : 0 ≤ R) (hu : μ * R ≤ width s) :
    3 * (1000 ^ 12 * (R ^ 2 / samples s)^12) / dust s ≤ fine μ ^ 24 := by
  have mp : 0 < μ := lt_of_lt_of_le zero_lt_one hm
  have lp := h.positive
  have tp := h.pos
  have np := h.count
  have huge : (2:ℝ)^11 * (3 * 1000^12 * 1000^24) ≤ v594492 s := by
    exact le_trans (by norm_num : (2:ℝ)^11 * (3 * 1000^12 * 1000^24) ≤ 2 * 10^144)
      ((le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.cycle_one (n:=72))).trans h.size.window)
  have w : (spread s)^24 ≤ (v594492 s)^4 := by
    rw [show (24:ℕ) = 6*4 by decide, pow_mul]
    refine pow_le_pow_left₀ (by have := h.spread_one; positivity) ?_ 4
    rw [spread,mul_pow,←pow_mul,←pow_mul]
    exact h.poly (by norm_num) (by decide)
  have g : 3 * 1000^12 * 1000^24 * v594492 s ^ 545 ≤ s.lam^11 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2 ^ 11)
    calc
      _ = 2^11 * (3 * 1000^12 * 1000^24) * v594492 s ^ 545 := by ring
      _ ≤ v594492 s ^ 16 * v594492 s ^ 545 := by
        exact mul_le_mul_of_nonneg_right (huge.trans (le_self_pow₀ h.one (by decide))) (by positivity)
      _ = (v594492 s ^ 51)^11 := by ring
      _ ≤ (2*s.lam)^11 := by gcongr; linarith only [h.lower]
      _ = _ := mul_pow _ _ _
  have q : (1000 * μ)^24 * (3*1000^12) * R^24 * (s.lam * v594492 s) ≤
      (samples s : ℝ)^12 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (qlow (s:=s)) 12)
    rw [div_pow,le_div_iff₀ (by positivity)]
    calc
      _ = (3*1000^12*1000^24) * (μ * R)^24 * (s.lam * v594492 s^13) := by ring
      _ ≤ (3*1000^12*1000^24) * (width s)^24 * (s.lam * v594492 s^13) := by gcongr
      _ = (3*1000^12*1000^24) * (v594492 s ^ 541 * spread s^24) * s.lam ^ 25 := by unfold width; ring
      _ ≤ (3*1000^12*1000^24) * (v594492 s ^ 541 * v594492 s^4) * s.lam ^ 25 := by gcongr
      _ = (3*1000^12*1000^24 * v594492 s ^ 545) * s.lam ^ 25 := by ring
      _ ≤ s.lam^11 * s.lam ^ 25 := mul_le_mul_of_nonneg_right g (by positivity)
      _ = (s.lam ^ 3)^12 := by ring
  unfold dust fine
  field_simp
  linarith only [q]

omit [v080436] h in
theorem loss_pos {μ : ℝ} (hm : 1 ≤ μ) : 0 < loss μ := by unfold loss; positivity

theorem dust_loss {μ : ℝ} (hm : 1 ≤ μ) (hu : μ ≤ s.lam) :
    fine μ + 2 * dust s ≤ loss μ := by
  have a := h.small_dust
  have b := mul_le_mul_of_nonneg_right hu h.dust_pos.le
  have mp : 0 < μ := by linarith only [hm]
  unfold fine loss
  field_simp
  linarith only [a,b]

theorem dust_bad : dust s + dust s ≤ loss s.lam := by
  have p : 0 < fine s.lam := by unfold fine; exact one_div_pos.mpr (mul_pos (by norm_num) h.positive)
  linarith only [h.dust_loss (by linarith only [h.scale]) le_rfl,p]

theorem high : s.lam * (32 * v594492 s) ≤ width s := by
  refine le_trans ?_ h.width_floor22
  refine mul_le_mul_of_nonneg_left ?_ h.positive.le
  rw [show 22 = 21 + 1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_right
    ((show 32 ≤ v594492 s by linarith only [h.big]).trans
      (le_self_pow₀ h.one (show 21 ≠ 0 by decide))) h.pos.le

end Window
end ErdosWoods.Three.Residue
