import Three.Residue.Numeric
import Three.Residue.Addition

/-!
# Budget for the two amplification steps

Exact projection avoids the square-root loss. At b=53 the critical inequality is λ ≥ 10⁶t²/ε² for
ε=δ⁵/10¹². The width condition in `SizesAt` covers the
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

theorem slender_room : 10^6 * v594492 s ^ 2 ≤ slender s ^ 2 * s.lam := by
  have p := h.pos
  have z : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  rw [←div_le_iff₀' (pow_pos h.slender_pos 2)]
  calc
    _ = 10 ^ 50 * cycles s ^ 20 * v594492 s ^ 52 := by
      rw [slender, accuracy]
      field_simp
      ring
    _ ≤ v594492 s ^ 53 / 2 := by
      have hz : 2 * 10 ^ 50 * cycles s ^ 20 ≤ v594492 s := by
        refine le_trans ?_ h.size.window
        change 2 * 10 ^ 50 * cycles s ^ 20 ≤ 2 * 10 ^ 144 * cycles s ^ 72
        have hz := h.cycle_one
        gcongr <;> norm_num
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), pow_succ' _ 52]
      convert mul_le_mul_of_nonneg_right hz (pow_nonneg p.le 52) using 1
      ring
    _ ≤ s.lam := h.lower

theorem boost_lower : 202 * (rho s : ℝ) ≤ boost s := by
  rw [boost,h.rho_eq]
  linarith only [sq_nonneg (accuracy s)⁻¹]

theorem boost_one : 1 ≤ boost s := by
  have q : 1 ≤ (rho s : ℝ) := by exact_mod_cast h.rho_one
  linarith only [h.boost_lower,q]

theorem boost_error : boost s ^ 2 * slender s ≤ accuracy s / 1000 := by
  have ep := h.epsilon
  have ht := h.pos
  rw [boost,slender]
  field_simp
  norm_num

theorem boost_full : 10^6 * boost s ^ 2 ≤ v594492 s ^ 21 := by
  have p := h.pos
  have z := h.cycle_one
  calc
    _ = (10^6 * 16384 ^ 2 * 100 ^ 4 * cycles s ^ 8) * v594492 s ^ 20 := by
      rw [boost,accuracy,inv_inv]
      ring
    _ ≤ (2 * 10 ^ 144 * cycles s ^ 72) * v594492 s ^ 20 := by
      gcongr ?_ * _ ^ ?_ * _ <;> norm_num
    _ ≤ v594492 s ^ 21 := by
      rw [pow_succ' _ 20]
      exact mul_le_mul_of_nonneg_right h.size.window (by positivity)

theorem boost_capacity : 1000 * boost s ^ 2 ≤ v594492 s ^ 21 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 10^6) (sq_nonneg _)).trans h.boost_full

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
    1000 * boost s ^ k * fund s ≤ s.J^2/10 := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  calc
    _ = 10^6 * boost s ^ k * credit s := by unfold fund; ring
    _ ≤ v594492 s^21 * (s.lam * s.J) := by
      have e := (mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ) ≤ 10^6)).trans h.boost_full
      exact mul_le_mul e h.credit_bound h.credit_pos.le (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10), sq]
      have hi := h.absorb (show 10 ≤ v594492 s by linarith only [h.big])
        (show 21 < 52 by decide)
      have buy : (10 * v594492 s ^ 21) * s.lam ≤ s.J :=
        (mul_le_mul_of_nonneg_right hi h.positive.le).trans_eq (sq _).symm |>.trans (h.power (by decide))
      linarith only [mul_le_mul_of_nonneg_right buy h.size.Jpos.le]

end Window
end ErdosWoods.Three.Residue
