import Three.Residue.Sampling

/-!
# Error tradeoff in finite group sampling

A single estimate applies if μ times the input range is at most
the window width. We will take μ to be either 1 or λ.
-/

set_option autoImplicit false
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
    3 * (R ^ 2 / samples s) / dust s ≤ fine μ ^ 2 := by
  have mp : 0 < μ := lt_of_lt_of_le zero_lt_one hm
  have lp := h.positive
  have tp := h.pos
  have np := h.count
  have g : 3 * 1000^2 ≤ v594492 s ^ 48 := by
    have h₁ := le_self_pow₀ h.one (show 48 ≠ 0 by decide)
    linarith only [h₁, h.size.huge]
  have q : (1000 * μ)^2 * 3 * R^2 * (s.lam * v594492 s) ≤ (samples s : ℝ) :=
    calc
      _ = (3 * 1000^2) * (μ * R)^2 * (s.lam * v594492 s) := by ring
      _ ≤ v594492 s ^ 48 * (width s)^2 * (s.lam * v594492 s) := by gcongr
      _ = s.lam ^ 3 * v594492 s ^ 95 := by unfold width; ring
      _ ≤ samples s := qlow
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
  unfold width
  refine mul_le_mul_of_nonneg_left ?_ h.positive.le
  rw [show 23 = 22 + 1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_right
    ((show 32 ≤ v594492 s by linarith only [h.big]).trans
      (le_self_pow₀ h.one (show 22 ≠ 0 by decide))) h.pos.le

end Window
end ErdosWoods.Three.Residue
