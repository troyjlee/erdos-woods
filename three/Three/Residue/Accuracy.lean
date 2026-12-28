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
    3 * (40000 ^ 96 * (R ^ 2 / samples s)^96) / dust s ≤ fine μ ^ 192 := by
  have mp : 0 < μ := lt_of_lt_of_le zero_lt_one hm
  have lp := h.positive
  have tp := h.pos
  have np := h.count
  have huge : (2:ℝ)^95 * (3 * 40000^96 * 1000^192) ≤ v594492 s ^ 22 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (h.size.huge) 22)
  have w : (spread s)^192 ≤ (v594492 s)^32 := by
    refine (pow_le_pow_right₀ h.spread_one (by decide : 192 ≤ 6*32)).trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by have := h.spread_one; positivity) ?_ 32
    rw [spread,mul_pow,←pow_mul,←pow_mul]
    exact h.poly (by norm_num) (by decide)
  have g : 3 * 40000^96 * 1000^192 * v594492 s ^ 3873 ≤ s.lam^95 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2 ^ 95)
    calc
      _ = 2^95 * (3 * 40000^96 * 1000^192) * v594492 s ^ 3873 := by ring
      _ ≤ v594492 s ^ 22 * v594492 s ^ 3873 := by
        exact mul_le_mul_of_nonneg_right (huge) (by positivity)
      _ = (v594492 s ^ 41)^95 := by ring
      _ ≤ (2*s.lam)^95 := by gcongr; linarith only [h.lower]
      _ = _ := mul_pow _ _ _
  have q : (1000 * μ)^192 * (3*40000^96) * R^192 * (s.lam * v594492 s) ≤
      (samples s : ℝ)^96 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (qlow (s:=s)) 96)
    rw [div_pow,le_div_iff₀ (by positivity)]
    calc
      _ = (3*40000^96*1000^192) * (μ * R)^192 * (s.lam * v594492 s^385) := by ring
      _ ≤ (3*40000^96*1000^192) * (width s)^192 * (s.lam * v594492 s^385) := by gcongr
      _ = (3*40000^96*1000^192) * (v594492 s ^ 3841 * spread s^192) * s.lam ^ 193 := by unfold width; ring
      _ ≤ (3*40000^96*1000^192) * (v594492 s ^ 3841 * v594492 s^32) * s.lam ^ 193 := by gcongr
      _ = (3*40000^96*1000^192 * v594492 s ^ 3873) * s.lam ^ 193 := by ring
      _ ≤ s.lam^95 * s.lam ^ 193 := mul_le_mul_of_nonneg_right g (by positivity)
      _ = (s.lam ^ 3)^96 := by ring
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
  refine le_trans ?_ h.width_floor18
  refine mul_le_mul_of_nonneg_left ?_ h.positive.le
  rw [show 18 = 17 + 1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_right
    ((show 32 ≤ v594492 s by linarith only [h.big]).trans
      (le_self_pow₀ h.one (show 17 ≠ 0 by decide))) h.pos.le

end Window
end ErdosWoods.Three.Residue
