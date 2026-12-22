module

public import Grid.Comparison.SixShareSum
public import Grid.Comparison.SixArch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The row constants in section 16

Separate the quadratic fees from the mark heights. Each fee limit
is a rational target for the endpoint computation of section 17.
The proof below checks the remaining archimedean terms and the
selected shared-column gains, including rounding.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def feeLimit (s : Size) : ℚ :=
  (match s with
  | .n8 => 1077062823770
  | .n16 => 1207346958411
  | .n32 => 1346433129468
  | .n50 => 1441502097918) / (factor:ℚ)

def CostChecks (s : Size) (C : Calibration) : Prop :=
  (factor:ℚ) * refundsHi s ≤ C.refund ∧
  (factor:ℚ) * (feeLimit s + archHi s - sharedLo s + gainHi s / 10^10) ≤ C.cost

instance (s : Size) (C : Calibration) : Decidable (CostChecks s C) := by
  unfold CostChecks
  infer_instance

theorem cost_checks (s : Size) : CostChecks s (Thousand.catalog s) := by
  cases s <;> decide +kernel

theorem refunds_bound (s : Size) (A : Finset ℕ) :
    ∑ p ∈ A, (factor:ℝ) * correction s p ≤ (Thousand.catalog s).refund := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_correction_le s A).trans
    (refunds_upper s)) factor_pos.le).trans ?_
  exact_mod_cast (cost_checks s).1

theorem cost_bound (s : Size) {fees : ℝ} (h : fees ≤ (feeLimit s:ℝ)) :
    (factor:ℝ) * (fees + arch s - shared s + gain s / 10^10) ≤
      (Thousand.catalog s).cost := by
  have hi := (Rat.cast_le (K:=ℝ)).mpr (cost_checks s).2
  push_cast at hi
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_sub (add_le_add h (arch_upper s)) (shared_lower s))
      (div_le_div_of_nonneg_right (gain_bounds s).2 (by positivity))) factor_pos.le).trans hi

#print axioms refunds_bound
#print axioms cost_bound
end ErdosWoods.Comparison.Four.Spectral
