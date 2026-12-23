import Three.Residue.Addition

/-!
# The sampling budget at the restricted scale

The twenty-fourth moment estimate allows a common choice of ⌈λ³/t⌉
for both projections at the reduced level size.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def shortWidth [v080436] (s : Sc) : ℝ := s.lam * v594492 s ^ 12 * spread s

def samples [v080436] (s : Sc) : ℕ := ⌈s.lam ^ 3 / v594492 s⌉₊
def dust [v080436] (s : Sc) : ℝ := (s.lam * v594492 s)⁻¹

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem count : 0 < samples s := Nat.ceil_pos.2 (div_pos (pow_pos h.positive _) h.pos)

omit h in
theorem qlow : s.lam ^ 3 / v594492 s ≤ samples s := Nat.le_ceil _

theorem qshort : (samples s : ℝ) ≤ 2 * s.lam ^ 3 / v594492 s := by
  have a : 1 ≤ s.lam^3 / v594492 s :=
    (one_le_div h.pos).mpr (h.tl.trans (le_self_pow₀ (by linarith only [h.scale]) (by decide)))
  unfold samples
  rw [mul_div_assoc]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ s.lam ^ 3 / v594492 s by linarith only [a]),a]

theorem qhigh : (samples s : ℝ) ≤ 2 * (s.lam ^ 3) :=
  h.qshort.trans (div_le_self (by have := h.positive; positivity) h.one)

theorem dust_pos : 0 < dust s := inv_pos.2 (mul_pos h.positive h.pos)

theorem dust_one : dust s ≤ 1 := inv_le_one_of_one_le₀
  (one_le_mul_of_one_le_of_one_le (by linarith only [h.scale]) h.one)

theorem short_pos : 0 < shortWidth s := by
  exact mul_pos (mul_pos h.positive (pow_pos h.pos _)) (zero_lt_one.trans_le h.spread_one)

theorem tier_upper {U : ℝ} (hu : U ≤ v594492 s^10) : U * shortWidth s ≤ width s := by
  refine (mul_le_mul_of_nonneg_right hu h.short_pos.le).trans_eq ?_
  unfold width shortWidth; ring

theorem short_le : shortWidth s ≤ width s := by simpa using h.tier_upper (one_le_pow₀ h.one)

theorem tier_fee {U : ℝ} (hu : 0 ≤ U) :
    (samples s : ℝ) * fee s (U * shortWidth s) ≤ U * credit s := by
  have lp := h.positive
  have ht := h.pos
  refine (mul_le_mul_of_nonneg_right h.qshort
    (mul_nonneg (mul_nonneg hu h.short_pos.le) h.friction_pos.le)).trans_eq ?_
  unfold shortWidth credit tariff
  field_simp

theorem charge_sample : (samples s : ℝ) * charge s ≤ s.J^2 := by
  have hp := h.pos
  have eq : charge s = fee s (v594492 s ^ 10 * shortWidth s) := by
    unfold charge tariff fee shortWidth; ring
  rw [eq]
  refine (h.tier_fee (by positivity)).trans ?_
  exact (h.funded (pow_le_pow_right₀ h.one (by decide))).trans (div_le_self (sq_nonneg _) (by norm_num))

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

theorem bad_sample : (samples s : ℝ) * s.w109547 7 ≤ dust s := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h.radius_sample
  unfold radius
  linarith only [h.shrink (show 6 ≤ 7 by decide),h.tiny 6]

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
