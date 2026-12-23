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
    3 * (9 * (R ^ 2 / samples s)^2) / dust s ≤ fine μ ^ 4 := by
  have mp : 0 < μ := lt_of_lt_of_le zero_lt_one hm
  have lp := h.positive
  have tp := h.pos
  have np := h.count
  have g : 27 * 1000^4 * v594492 s ^ 55 ≤ s.lam :=
    h.absorb (le_trans (by norm_num) h.size.huge) (by decide)
  have q : (1000 * μ)^4 * 27 * R^4 * (s.lam * v594492 s) ≤ (samples s : ℝ)^2 :=
    calc
      _ = (27 * 1000^4) * (μ * R)^4 * (s.lam * v594492 s) := by ring
      _ ≤ (27 * 1000^4) * (width s)^4 * (s.lam * v594492 s) := by gcongr
      _ = (27 * 1000^4 * v594492 s ^ 55) * (v594492 s ^ 38 * s.lam ^ 5) := by unfold width; ring
      _ ≤ s.lam * (v594492 s ^ 38 * s.lam ^ 5) := mul_le_mul_of_nonneg_right g (by positivity)
      _ = (s.lam ^ 3 * v594492 s ^ 19)^2 := by ring
      _ ≤ (samples s : ℝ)^2 := by gcongr; exact qlow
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
