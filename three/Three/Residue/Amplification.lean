import Three.Residue.Numeric
import Three.Residue.Addition

/-!
# Budget for the two amplification steps

At b=190 the critical inequality is λ ≥ t⁶/ε³ for
ε=δ¹²/(10²⁴t). The width condition in `Sizes` is exactly the
remaining scalar factor in that inequality.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem slender_pos : 0 < slender s := by
  have ep := h.epsilon
  have tp := h.pos
  unfold slender
  positivity

theorem slender_room : v594492 s ^ 6 ≤ slender s ^ 3 * s.lam := by
  have p := h.pos
  have z : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  rw [←div_le_iff₀' (pow_pos h.slender_pos 3)]
  calc
    _ = 10 ^ 144 * cycles s ^ 72 * v594492 s ^ 189 := by
      rw [slender, accuracy]
      field_simp
      ring
    _ ≤ v594492 s ^ 190 / 2 := by
      have hz : 2 * 10 ^ 144 * cycles s ^ 72 ≤ v594492 s := h.size.window
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), pow_succ' _ 189]
      convert mul_le_mul_of_nonneg_right hz (pow_nonneg p.le 189) using 1
      ring
    _ ≤ s.lam := h.lower

theorem boost_lower : 202 * (rho s : ℝ) ≤ boost s := by
  rw [boost,h.rho_eq]
  linarith only [sq_nonneg (accuracy s)⁻¹]

theorem boost_one : 1 ≤ boost s := by
  have q : 1 ≤ (rho s : ℝ) := by exact_mod_cast h.rho_one
  linarith only [h.boost_lower,q]

theorem square_slender : √(v594492 s * slender s) = accuracy s ^ 6 / 10^12 := by
  have p := h.pos
  rw [show v594492 s * slender s = (accuracy s ^ 6 / 10^12)^2 by
    unfold slender
    field_simp]
  exact Real.sqrt_sq (by positivity)

theorem boost_three : boost s ^ 3 * √(v594492 s * slender s) ≤ 1 := by
  have ep := h.epsilon
  rw [boost,h.square_slender]
  field_simp
  norm_num

theorem boost_error : boost s ^ 2 * √(v594492 s * slender s) ≤ accuracy s ^ 2 / 10000 := by
  have ep := h.epsilon
  rw [boost,h.square_slender]
  field_simp
  norm_num

theorem boost_capacity : 1000 * boost s ^ 2 ≤ v594492 s ^ 21 := by
  have p := h.pos
  have z := h.cycle_one
  calc
    _ = (1000 * 4096 ^ 2 * 100 ^ 4 * cycles s ^ 8) * v594492 s ^ 20 := by
      rw [boost,accuracy,inv_inv]
      ring
    _ ≤ (2 * 10 ^ 144 * cycles s ^ 72) * v594492 s ^ 20 := by
      gcongr ?_ * _ ^ ?_ * _ <;> norm_num
    _ ≤ v594492 s ^ 21 := by
      rw [pow_succ' _ 20]
      exact mul_le_mul_of_nonneg_right h.size.window (by positivity)

theorem boost_width {k : ℕ} (hk : k ≤ 2) :
    1000 * boost s ^ k * s.lam * v594492 s ^ 2 ≤ width s := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  calc
    _ ≤ v594492 s ^ 21 * s.lam * v594492 s ^ 2 := by
      have q : 1000 * boost s ^ k ≤ v594492 s ^ 21 :=
        (mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ)≤1000)).trans h.boost_capacity
      gcongr
    _ = width s := by unfold width; ring

theorem boost_fund {k : ℕ} (hk : k ≤ 2) :
    1000 * boost s ^ k * fund s ≤ s.J := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  calc
    _ ≤ v594492 s ^ 21 * fund s :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ)≤1000)).trans h.boost_capacity)
        (by unfold fund; positivity)
    _ = v594492 s ^ 115 * s.lam ^ 5 := by unfold fund; ring
    _ ≤ _ := h.gap (h.room (by decide)) (by decide)

end Window
end ErdosWoods.Three.Residue
