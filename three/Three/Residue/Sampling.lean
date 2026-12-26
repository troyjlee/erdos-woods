import Three.Residue.Addition

/-!
# The sampling budget at the restricted scale

The thirty-second moment estimate allows a common choice of ⌈λ³/t³⌉
for both projections at the reduced level size.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def shortWidth [v080436] (s : Sc) : ℝ := s.lam * v594492 s ^ 12 * spread s

def stageWidth [v080436] (s : Sc) := 1000 * s.lam * v594492 s^2

def samples [v080436] (s : Sc) : ℕ := ⌈s.lam ^ 3 / v594492 s^4⌉₊
def dust [v080436] (s : Sc) : ℝ := (s.lam * v594492 s)⁻¹

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem count : 0 < samples s := Nat.ceil_pos.2 (div_pos (pow_pos h.positive _) (pow_pos h.pos _))

omit h in
theorem qlow : s.lam ^ 3 / v594492 s^4 ≤ samples s := Nat.le_ceil _

theorem qshort : (samples s : ℝ) ≤ 2 * s.lam ^ 3 / v594492 s^4 := by
  have a : 1 ≤ s.lam^3 / v594492 s^4 :=
    (one_le_div (pow_pos h.pos 4)).mpr ((h.room (by decide)).trans (le_self_pow₀ (by linarith only [h.scale]) (by decide)))
  unfold samples
  rw [mul_div_assoc]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ s.lam ^ 3 / v594492 s^4 by linarith only [a]),a]

theorem qhigh : (samples s : ℝ) ≤ 2 * (s.lam ^ 3) :=
  h.qshort.trans (div_le_self (by have := h.positive; positivity) (one_le_pow₀ h.one))

theorem dust_pos : 0 < dust s := inv_pos.2 (mul_pos h.positive h.pos)

theorem dust_one : dust s ≤ 1 := inv_le_one_of_one_le₀
  (one_le_mul_of_one_le_of_one_le (by linarith only [h.scale]) h.one)

theorem short_pos : 0 < shortWidth s := by
  exact mul_pos (mul_pos h.positive (pow_pos h.pos _)) (zero_lt_one.trans_le h.spread_one)

theorem tier_upper {U : ℝ} (hu : U ≤ v594492 s^10) : U * shortWidth s ≤ width s := by
  refine (mul_le_mul_of_nonneg_right hu h.short_pos.le).trans_eq ?_
  unfold width shortWidth; ring

theorem short_le : shortWidth s ≤ width s := by simpa using h.tier_upper (one_le_pow₀ h.one)

theorem stage_floor : 1000 * s.lam * v594492 s^2 ≤ stageWidth s := by
  have _ := h.pos
  exact le_rfl

theorem stage_pos : 2 ≤ stageWidth s := by
  have a := le_mul_of_one_le_right h.positive.le (one_le_pow₀ h.one (n:=2))
  unfold stageWidth
  linarith only [a,h.scale]

theorem tier_fee {U : ℝ} (hu : 0 ≤ U) :
    (samples s : ℝ) * fee s (U * stageWidth s) ≤ U * credit s := by
  have lp := h.positive
  have ht := h.pos
  have cp := h.friction_pos
  have large : 1000 ≤ spread s := by
    unfold spread
    exact (show (1000:ℝ) ≤ 3 * 10^15 by norm_num).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.cycle_one))
  calc
    _ ≤ (2*s.lam^3 / v594492 s^4) * (U * stageWidth s * friction s) :=
      mul_le_mul_of_nonneg_right h.qshort
        (mul_nonneg (mul_nonneg hu ((by norm_num : (0:ℝ) ≤ 2).trans h.stage_pos)) cp.le)
    _ = U * (s.lam^4 * (2/v594492 s^2 * (1000 * friction s))) := by
      unfold stageWidth
      field_simp
    _ ≤ _ := by unfold credit tariff; gcongr

theorem charge_sample : (samples s : ℝ) * charge s ≤ s.J^2 := by
  have lp := h.positive
  have ht := h.pos
  have cp := h.tariff_pos
  calc
    _ ≤ (2*s.lam^3 / v594492 s^4) * charge s := mul_le_mul_of_nonneg_right h.qshort
      (by unfold charge; positivity)
    _ = v594492 s^20 * credit s := by unfold credit charge; field_simp
    _ ≤ _ := (h.funded (pow_le_pow_right₀ h.one (by decide))).trans (div_le_self (sq_nonneg _) (by norm_num))

theorem radius_sample : (samples s : ℝ) * radius s ≤ dust s := by
  have lp := h.positive
  have ht := h.pos
  refine (mul_le_mul_of_nonneg_right h.qhigh h.radius_pos.le).trans ?_
  rw [dust, radius, Sc.w109547, inv_pow, ←one_div (s.lam ^ 6), ←one_div (s.lam * v594492 s)]
  field_simp
  have a := h.absorb (show (20:ℝ) ≤ v594492 s by linarith only [h.big])
    (show 1 < 50 by decide)
  rw [pow_one] at a
  nlinarith only [a, h.scale, sq_nonneg (s.lam-1)]

theorem bad_sample : (samples s : ℝ) * s.w109547 5 ≤ dust s := by
  refine (mul_le_mul_of_nonneg_right h.qhigh (h.tiny _).le).trans ?_
  have hl := h.positive
  have ht := h.pos
  unfold dust Sc.w109547
  field_simp
  simpa using h.absorb h.ord (by decide : 1 < 50)

theorem small_dust : 10^6 * s.lam * dust s ≤ 1 := by
  have lp := h.positive
  have ht := h.pos
  rw [dust, mul_inv_le_iff₀ (by positivity), one_mul, mul_comm (10 ^ 6 : ℝ)]
  exact mul_le_mul_of_nonneg_left h.big lp.le

theorem dust_bound : 10^6 * dust s ≤ 1 := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) (show 1 ≤ s.lam by linarith only [h.scale]))
    h.dust_pos.le) h.small_dust

end Window
end ErdosWoods.Three.Residue
