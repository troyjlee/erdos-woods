module

public import Grid.Comparison.SixLossChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The certified bounds hold at every valuation

The last measured entry continues to bound the entire infinite tail.
For a prime in the numerator or denominator the positive part vanishes
at valuation twelve.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real

variable {C : Calibration} {s : Size} {e : ℕ}

theorem factor_pos : 0 < (factor:ℝ) := by unfold factor; positivity

theorem LossChecks.measured (h : LossChecks s C) (he : 0 < e) :
    (factor:ℝ) * measuredCost s e ≤ C.L e := by
  obtain ⟨_,len,_,endpt,table⟩ := h
  by_cases small : e ≤ C.measured.length
  · have l := table (e-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel he] at l
    refine (mul_le_mul_of_nonneg_left (measured_upper s e) factor_pos.le).trans ?_
    exact_mod_cast l
  have high : C.L e = C.L C.measured.length := by
    simp only [Calibration.L,ite_eq_right he.ne',ite_eq_right (by omega : C.measured.length ≠ 0),
      min_eq_right (by omega : C.measured.length-1 ≤ e-1),min_self]
  rw [high]
  refine (mul_le_mul_of_nonneg_left (tail_bound s (by omega : 7 ≤ e)) factor_pos.le).trans ?_
  have large : (C.measured.length:ℝ)+1 ≤ e := by exact_mod_cast (by omega : C.measured.length+1 ≤ e)
  have height : (7:ℝ) ≤ e := by exact_mod_cast (by omega : 7 ≤ e)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [height] :
    (0:ℝ) < 6*(e-1))]
  have bound : (factor:ℝ) ≤ 6*C.measured.length*C.L C.measured.length := by exact_mod_cast endpt
  linarith only [bound, mul_le_mul_of_nonneg_right large
    (Nat.cast_nonneg (α:=ℝ) (C.L C.measured.length))]

theorem mass_pos (s : Size) : 0 < mass2 s := by cases s <;> decide +kernel

theorem LossChecks.mass (h : LossChecks s C) :
    (factor:ℝ) * (mass2 s:ℝ) ≤ 12*C.twelfth := by
  exact_mod_cast h.2.2.1

theorem LossChecks.unmeasured (h : LossChecks s C) (he : 0 < e) :
    (factor:ℝ) * (mass2 s:ℝ) * max 0 (1-e/12 : ℝ) ≤ C.V e := by
  rw [Calibration.V,ite_eq_right he.ne']
  rcases le_or_gt e 12 with hi|hi
  · have l : (e:ℝ) ≤ 12 := by exact_mod_cast hi
    rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_ofNat,max_eq_right (by linarith : (0:ℝ) ≤ 1-e/12)]
    linarith only [mul_le_mul_of_nonneg_right h.mass (sub_nonneg.mpr l)]
  have l : (12:ℝ) < e := by exact_mod_cast hi
  rw [max_eq_left (by linarith : (1:ℝ)-e/12 ≤ 0), mul_zero]
  exact Nat.cast_nonneg _

theorem ordinary_measured (s : Size) (he : 0 < e) :
    (factor:ℝ) * measuredCost s e ≤ (Thousand.catalog s).L e :=
  (Thousand.loss_checks s).measured he

theorem ordinary_unmeasured (s : Size) (he : 0 < e) :
    (factor:ℝ) * (mass2 s:ℝ) * max 0 (1-e/12 : ℝ) ≤ (Thousand.catalog s).V e :=
  (Thousand.loss_checks s).unmeasured he

#print axioms ordinary_measured
#print axioms ordinary_unmeasured
end ErdosWoods.Comparison.Four.Spectral
