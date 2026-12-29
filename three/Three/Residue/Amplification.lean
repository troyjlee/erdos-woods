import Three.Residue.Numeric
import Three.Residue.Sampling

/-!
# Budget for the two amplification steps

Exact projection avoids the square-root loss. At b=41 the critical inequality is λ ≥ 10⁶(pulse s)²/ε² for
ε=1/(8 t²⁰). The width condition in `SizesAt` covers the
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
  have ep := h.epsilon.trans_le h.diagonal_le
  have tp := h.pos
  unfold slender
  positivity

theorem ample_room : 10^9 * pulse s ^ 2 ≤ slender s ^ 2 * s.lam := by
  have p := h.pos
  have z : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  rw [←div_le_iff₀' (pow_pos h.slender_pos 2)]
  calc
    _ = (441 * (4/3)^2 * 10 ^ 9) * cycles s ^ 2 * v594492 s ^ 40 := by
      rw [slender, pulse]
      field_simp
      ring
    _ ≤ v594492 s ^ 41 / 2 := by
      have hz : 2 * (441 * (4/3)^2 * 10 ^ 9) * cycles s ^ 2 ≤ v594492 s := by
        refine le_trans ?_ h.size.window
        change 2 * (441 * (4/3)^2 * 10 ^ 9) * cycles s ^ 2 ≤ 2 * 10 ^ 144 * cycles s ^ 72
        have hz := h.cycle_one
        gcongr <;> norm_num
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), pow_succ' _ 40]
      convert mul_le_mul_of_nonneg_right hz (pow_nonneg p.le 40) using 1
      ring
    _ ≤ s.lam := h.lower

theorem slender_room : 10^6 * pulse s ^ 2 ≤ slender s ^ 2 * s.lam := by
  linarith only [h.ample_room,sq_nonneg (pulse s)]

variable [row : TowerRow]

theorem boost_lower : 13 * (rho s : ℝ) ≤ boost s := by
  rw [boost,h.rho_eq]
  linarith only [sq_nonneg (target s)⁻¹]

theorem boost_one : 1 ≤ boost s := by
  have q : 1 ≤ (rho s : ℝ) := by exact_mod_cast h.rho_one
  linarith only [h.boost_lower,q]

theorem price_lower : 10 * (rho s : ℝ) ≤ price s := by
  rw [price,h.rho_eq]
  linarith only [sq_nonneg (target s)⁻¹]

theorem price_le : price s ≤ boost s := by
  have := h.pos
  unfold price boost
  linarith only [sq_nonneg (target s)⁻¹]

theorem price_one : 1 ≤ price s := by
  have q : 1 ≤ (rho s : ℝ) := by exact_mod_cast h.rho_one
  linarith only [h.price_lower,q]

theorem price_pow (k : ℕ) : price s ^ k ≤ boost s ^ k :=
  pow_le_pow_left₀ (zero_le_one.trans h.price_one) h.price_le _

/-- Before the second shear even the larger signal tolerance
fits because at most one amplification has been applied. -/
theorem boost_error {j : ℕ} (hj : j ≤ 2) (hr : j = row.index) :
    signal j * (boost s ^ j * slender s) ≤ target s / 27 := by
  have ht := h.pos
  have hz : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  by_cases e : j = 2
  · rw [e, signal, boost,slender,target,initialAcc,
      ite_eq_right (show row.index ≠ 1 by omega),diagonalAcc]
    norm_num
    field_simp
    norm_num
  have h₀ := h.poly (a:=40000000) (j:=3) (by norm_num) (by decide)
  have h₁ := le_self_pow₀ h.one (by decide : 8 ≠ 0)
  have h₂ := h.slender_pos
  have h₃ := h.boost_one
  have h₄ := h.initial_lo row.index
  have h₅ : boost s ≤ 65 * (accuracy s)⁻¹ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr h.target_pos.le)
      (inv_anti₀ h.epsilon h₄) _) (by norm_num)
  calc
    _ ≤ 3 * ((65 * (accuracy s)⁻¹ ^ 2) * slender s) :=
      mul_le_mul (signal_bounds j).2 (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ h₃ (show j ≤ 1 by omega)).trans (by rw [pow_one]; exact h₅)) h₂.le)
          (by positivity) (by norm_num)
    _ ≤ accuracy s / 27 := by
      rw [slender, accuracy]
      field_simp
      linarith only [h₀,h₁,ht]
    _ ≤ _ := div_le_div_of_nonneg_right h₄ (by norm_num)

/-- A diagonal estimate suffices for height even though the first row
has a larger amplification factor than the second. -/
theorem diagonal_budget {j : ℕ} (hj : j = 2) (hr : j = row.index) :
    18 * price s ^ j ≤ 49/10 * v594492 s ^ 16 := by
  rw [hj,price,target,initialAcc,ite_eq_right (show row.index ≠ 1 by omega),diagonalAcc,inv_inv]
  linarith only [pow_pos h.pos 16]

theorem boost_le : boost s ≤ 160 * (accuracy s)⁻¹ ^ 2 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr h.target_pos.le)
    (inv_anti₀ h.epsilon (h.initial_lo _)) _) (by norm_num : (0:ℝ) ≤ 65)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem boost_full : 10^6 * boost s ^ 2 ≤ v594492 s ^ 21 := by
  have p := h.pos
  have z := h.cycle_one
  calc
    _ ≤ 10^6 * (160 * (accuracy s)⁻¹ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h.boost_one)
        h.boost_le _) (by norm_num)
    _ = (10^6 * 160 ^ 2 * 20 ^ 4 * cycles s ^ 4) * v594492 s ^ 16 := by
      rw [accuracy,inv_inv]
      ring
    _ ≤ (2 * 10 ^ 144 * cycles s ^ 72) * v594492 s ^ 16 := by
      gcongr ?_ * _ ^ ?_ * _ <;> norm_num
    _ ≤ v594492 s ^ 17 := by
      rw [pow_succ' _ 16]
      exact mul_le_mul_of_nonneg_right h.size.window (by positivity)
    _ ≤ _ := pow_le_pow_right₀ h.one (by decide)

theorem boost_capacity : 1000 * boost s ^ 2 ≤ v594492 s ^ 21 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 10^6) (sq_nonneg _)).trans h.boost_full

theorem short_width {k : ℕ} (hk : k ≤ 1) :
    1000 * boost s ^ k * s.lam * v594492 s ^ 2 ≤ shortWidth s := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  have q : 1000 * boost s ^ k ≤ v594492 s ^ 8 * spread s := by
    refine (mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ)≤1000)).trans ?_
    rw [pow_one]
    refine (mul_le_mul_of_nonneg_left h.boost_le (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
    rw [accuracy,inv_inv,spread]
    have z := h.cycle_one
    have cp : 0 ≤ cycles s := by linarith
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z (by decide : 2 ≤ 4)) (pow_nonneg hp.le 8),
      mul_nonneg (pow_nonneg hp.le 8) (pow_nonneg cp 4)]
  calc
    _ ≤ (v594492 s ^ 8 * spread s) * s.lam * v594492 s ^ 2 := by gcongr
    _ = shortWidth s := by unfold shortWidth; ring

theorem boost_eight : v594492 s^8/2 ≤ boost s := by
  have ep := h.epsilon.trans_le h.diagonal_le
  have q : 65 * (diagonalAcc s)⁻¹ ^ 2 ≤ boost s :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr ep.le)
      (inv_anti₀ h.target_pos (h.initial_hi _)) _) (by norm_num)
  rw [diagonalAcc, inv_inv] at q
  linarith only [q, pow_nonneg h.pos.le 8]

theorem boost_width {k : ℕ} (hk : k ≤ 2) :
    1000 * boost s ^ k * s.lam * v594492 s ^ 2 ≤ width s := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  have q : 1000 * boost s ^ k ≤ v594492 s ^ 16 * spread s := by
    refine (mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ)≤1000)).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h.boost_one)
      h.boost_le 2) (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
    rw [accuracy,inv_inv,spread]
    have := h.cycle_one
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (by decide : 4 ≤ 4)) (pow_nonneg hp.le 16), mul_nonneg (pow_nonneg hp.le 16) (pow_nonneg (show 0 ≤ cycles s by linarith) 4)]
  calc
    _ ≤ (v594492 s ^ 16 * spread s) * s.lam * v594492 s ^ 2 := by gcongr
    _ = width s := by unfold width; ring

theorem boost_fund {k : ℕ} (hk : k ≤ 2) :
    1000 * boost s ^ k * fund s ≤ s.J^2/10 := by
  have kb := pow_le_pow_right₀ h.boost_one hk
  have hp := h.pos
  have lp := h.positive
  calc
    _ ≤ 10^6 * boost s ^ k * credit s := by
      unfold fund
      linarith only [mul_nonneg (pow_nonneg (zero_le_one.trans h.boost_one) k) h.credit_pos.le]
    _ ≤ s.J^2 / 1000 := h.funded
      ((mul_le_mul_of_nonneg_left kb (by norm_num : (0:ℝ) ≤ 10^6)).trans h.boost_full)
    _ ≤ s.J^2 / 10 := by linarith only [sq_nonneg s.J]

end Window
end ErdosWoods.Three.Residue
