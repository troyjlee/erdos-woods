import Three.Residue.IntervalScale
import P.M54950

/-!
# Precision for the two interval constructions
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open w439130.E.w969710
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem cycle_bound : 200 * cycles s ^ 2 ≤ √(v594492 s) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc
    _ = 200 ^ 2 * cycles s ^ 4 := by ring
    _ ≤ 2 * 10 ^ 144 * cycles s ^ 72 := by
      have p : 1 ≤ cycles s := h.cycle_one
      gcongr <;> norm_num
    _ ≤ _ := h.size.window

theorem step_precise : w349483 (v594492 s) ≤ stepAccuracy s := by
  have p := h.pos
  have z : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  unfold w349483 stepAccuracy
  rw [inv_pow, div_eq_mul_inv, ←mul_inv]
  exact inv_anti₀ (by positivity) (by
    refine le_trans ?_ (show 200 * cycles s ^ 2 * v594492 s ^ 5 ≤ _ by
      rw [mul_comm (v594492 s ^ 5)]
      exact mul_le_mul_of_nonneg_right h.cycle_bound (by positivity))
    gcongr
    · exact h.one
    · decide)

theorem step_eps : (v594492 s)⁻¹ ^ 6 ≤ stepAccuracy s := by
  have p := h.pos
  have ht : √(v594492 s) ≤ v594492 s :=
    Real.sqrt_le_iff.mpr ⟨p.le,le_self_pow₀ h.one two_ne_zero⟩
  have hs := Real.sqrt_pos.2 p
  refine le_trans ?_ h.step_precise
  rw [w349483,pow_succ,div_eq_mul_inv]
  gcongr

theorem step_almost : 1000 * s.w109547 1 ≤ stepAccuracy s := by
  have lp := h.positive
  have ht := h.pos
  refine le_trans ?_ h.step_eps
  rw [Sc.w109547,pow_one,inv_pow,←div_eq_mul_inv,←one_div,div_le_div_iff₀ lp
    (by positivity),one_mul]
  exact h.absorb (by linarith only [h.big]) (by decide)

theorem step_le : stepAccuracy s ≤ accuracy s := by
  have a := mul_le_mul_of_nonneg_right h.cycle_one
    (show 0 ≤ 8 * stepAccuracy s by have := h.step_pos; positivity)
  linarith only [a,h.step_cost,h.step_pos]

theorem precise : w349483 (v594492 s) ≤ accuracy s := h.step_precise.trans h.step_le

theorem scale_eps : (v594492 s)⁻¹ ^ 6 ≤ accuracy s := h.step_eps.trans h.step_le

theorem almost : 1000 * s.w109547 1 ≤ accuracy s := h.step_almost.trans h.step_le

theorem tol : accuracy s ≤ 1 / 1000 := by
  have hp := h.pos
  have hz := h.cycle_one
  have h1 : (1000:ℝ) ≤ v594492 s ^ 4 :=
    (show (1000:ℝ) ≤ v594492 s by linarith only [h.big]).trans (le_self_pow₀ h.one (by decide))
  rw [accuracy, one_div]
  refine inv_anti₀ (by norm_num) (h1.trans ?_)
  exact le_mul_of_one_le_left (by positivity) (by nlinarith)

theorem diagonal_tol : diagonalAcc s ≤ 1 / 1000 := by
  have h1 : (10000:ℝ) ≤ v594492 s ^ 4 :=
    (show (10000:ℝ) ≤ v594492 s by linarith only [h.big]).trans (le_self_pow₀ h.one (by decide))
  rw [diagonalAcc,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [h1])

theorem lam_eps : 1000 ≤ s.lam * accuracy s := by
  have lp := h.positive
  have q := h.almost
  rw [Sc.w109547,pow_one,←div_eq_mul_inv,div_le_iff₀ lp,mul_comm] at q
  exact q

end Window
end ErdosWoods.Three.Residue
