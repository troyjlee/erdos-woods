import Three.Residue.Addition

/-!
# The sampling budget at the restricted scale

The choice of an integral power of t in the sample size avoids any
real fractional powers. The exponent 48 suffices for both projections.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def samples [v080436] (s : Sc) : ℕ := ⌈s.lam ^ 3 * v594492 s ^ 48⌉₊
def dust [v080436] (s : Sc) : ℝ := (s.lam * v594492 s)⁻¹

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem count : 0 < samples s := Nat.ceil_pos.2 (mul_pos (pow_pos h.positive _) (pow_pos h.pos _))

omit h in
theorem qlow : s.lam ^ 3 * v594492 s ^ 48 ≤ samples s := Nat.le_ceil _

theorem qhigh : (samples s : ℝ) ≤ 2 * (s.lam ^ 3 * v594492 s ^ 48) := by
  have a := one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith only [h.scale])
  have b := one_le_pow₀ (n := 48) h.one
  have c := one_le_mul_of_one_le_of_one_le a b
  unfold samples
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ s.lam ^ 3 * v594492 s ^ 48 by linarith),c]

theorem dust_pos : 0 < dust s := inv_pos.2 (mul_pos h.positive h.pos)

theorem dust_one : dust s ≤ 1 := inv_le_one_of_one_le₀
  (one_le_mul_of_one_le_of_one_le (by linarith only [h.scale]) h.one)

theorem charge_sample : (samples s : ℝ) * charge s ≤ credit s := by
  have lp := h.positive
  have ht := h.pos
  unfold charge
  calc
    _ ≤ 2 * (s.lam ^ 3 * v594492 s ^ 48) * (s.lam * v594492 s ^ 25) := by
      gcongr
      exact h.qhigh
    _ = s.lam ^ 4 * (2 * v594492 s ^ 73) := by ring
    _ ≤ s.lam ^ 4 * (v594492 s ^ 2 * v594492 s ^ 73) := by
      gcongr
      exact h.ord.trans (le_self_pow₀ h.one two_ne_zero)
    _ = credit s := by unfold credit; rw [←pow_add]

theorem radius_sample : (samples s : ℝ) * radius s ≤ dust s := by
  have lp := h.positive
  have ht := h.pos
  refine (mul_le_mul_of_nonneg_right h.qhigh h.radius_pos.le).trans ?_
  rw [dust, radius, Sc.w109547, inv_pow, ←one_div (s.lam ^ 6), ←one_div (s.lam * v594492 s)]
  field_simp
  have a := h.absorb (show (20:ℝ) ≤ v594492 s by linarith only [h.big])
    (show 49 < 159 by decide)
  nlinarith only [a, h.scale, sq_nonneg (s.lam-1)]

theorem bad_sample : (samples s : ℝ) * s.w109547 12 ≤ dust s := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h.radius_sample
  unfold radius
  linarith only [h.shrink (show 6 ≤ 12 by decide),h.tiny 6]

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
