module

public import Grid.Comparison.SixIntegralReference
public import Grid.Comparison.SixIntegralLoss
public import Grid.Comparison.SixIntegralShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local charges for measured and unmeasured primes

A measured ordinary prime pays a truncated triangular loss. An
unmeasured prime pays only for the negative part of the lower bound
on the central coefficient. At 2 and 3 the reduced weight, extraction
and surcharge replace these ordinary terms.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real

/-- The local weight remaining after the exceptional-prime reduction. -/
def effWeight (p e : ℕ) : ℝ := (e:ℝ) - (deficit p e:ℝ)

/-- The first coefficient can be negative in the valuation-one cases. -/
def exceptionalFloor (p e : ℕ) : ℝ :=
  effWeight p e - if e = 1 then 1 / ((p:ℝ)-1) else 0

theorem effWeight_nonneg (p e : ℕ) : 0 ≤ effWeight p e := by
  unfold effWeight
  apply sub_nonneg.mpr
  suffices h : deficit p e ≤ (e:ℚ) by exact_mod_cast h
  unfold deficit
  split
  · exact_mod_cast (min_le_left e 3)
  split
  · apply min_le_left
  · positivity

theorem effWeight_one {p : ℕ} (hp : p = 2 ∨ p = 3) : effWeight p 1 = 0 := by
  rcases hp with rfl|rfl <;> norm_num [effWeight,deficit,min_def]

theorem shortage_zero (b z : ℝ) : shortage 0 b z = max 0 (-b) := by
  unfold shortage
  rw [mul_zero,zero_mul,zero_sub]
  by_cases h : 0 ≤ b
  · rw [min_eq_left h, neg_zero,max_eq_left (neg_nonpos.mpr h)]
  · rw [min_eq_right (le_of_not_ge h),max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]

theorem shortage_none {h : ℝ} (hh : 0 ≤ h) (z : ℝ) : shortage h h z = 0 := by
  have le : 2*h*pivot 0 z ≤ h := by
    rw [mul_comm 2, mul_assoc, pivot_height]
    linarith only [mul_nonneg hh (abs_nonneg (z/6 - 1))]
  unfold shortage
  rw [min_eq_left le,sub_self]

theorem shortage_exceptional {p : ℕ} (hp : p = 2 ∨ p = 3) (e : ℕ) (z : ℝ) :
    shortage (effWeight p e) (exceptionalFloor p e) z =
      if e = 1 then 1/((p:ℝ)-1) else 0 := by
  unfold exceptionalFloor
  by_cases he : e = 1
  · subst e
    rw [ite_eq_left rfl, effWeight_one hp, shortage_zero]
    rcases hp with rfl|rfl <;> norm_num
  · rw [ite_eq_right he, sub_zero, shortage_none (effWeight_nonneg p e)]

theorem Size.inner_exceptional (s : Size) {p : ℕ} (hp : p = 2 ∨ p = 3) (e : ℕ) :
    s.inner (shortage (effWeight p e) (exceptionalFloor p e)) = (surcharge s p e:ℝ) := by
  rw [funext (shortage_exceptional hp e),s.inner_const]
  unfold surcharge
  split <;> push_cast <;> ring

namespace PivotBounds
variable {s : Size} {F : Slot → ℝ → ℝ} {G : ℝ → ℝ}
    {e p : ℕ} {b : ℝ} {u : Slot → ℝ}

private theorem log_nat_nonneg (p : ℕ) : 0 ≤ log (p:ℝ) := by
  by_cases h : p = 0
  · simp [h]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem measured_raw (bounds : PivotBounds s F G (e:ℝ) u ((e:ℝ)-1)) (he : 0 < e) :
    e*gain s - measuredCost s e + s.integrate (fun x _ => u x) ≤
      s.layers F G - e*(log 2 / 6) := by
  have h := bounds.lower
  have eq : s.inner (shortage e (e-1:ℝ)) = measuredCost s e := weightIntegral_deficit s he
  rw [eq] at h
  linarith only [h]

theorem measured (bounds : PivotBounds s F G (e:ℝ) (shiftCredit p e) ((e:ℝ)-1))
    (he : 0 < e) :
    (e*gain s-measuredCost s e)*log p + (primeShare s p-correction s p) ≤
      (s.layers F G - e*(log 2/6))*log p := by
  have h := mul_le_mul_of_nonneg_right (bounds.measured_raw he) (log_nat_nonneg p)
  rw [add_mul,shiftCredit_integral,ite_eq_right he.ne'] at h
  exact h

theorem unmeasured_raw (bounds : PivotBounds s F G 0 u b) :
    s.integrate (fun x _ => u x) - (mass2 s:ℝ)*max 0 (-b) ≤ s.layers F G := by
  have h := bounds.lower
  rw [funext (shortage_zero b),s.inner_const,zero_mul,zero_mul,zero_add,sub_zero,mul_comm] at h
  exact h

theorem unmeasured (bounds : PivotBounds s F G 0 (shiftCredit p 0) b) :
    primeShare s p - (mass2 s:ℝ)*max 0 (-b)*log p ≤ s.layers F G * log p := by
  have h := mul_le_mul_of_nonneg_right bounds.unmeasured_raw (log_nat_nonneg p)
  rw [sub_mul,shiftCredit_integral,ite_eq_left rfl,sub_zero] at h
  exact h

theorem exceptional (bounds : PivotBounds s F G (effWeight p e)
    (fun x => (extraction x.mark p e:ℝ)) (exceptionalFloor p e)) (hp : p=2 ∨ p=3) :
    e*gain s-smallCost s p e ≤ s.layers F G - effWeight p e*(log 2/6) := by
  have h := bounds.lower
  rw [s.inner_exceptional hp,s.integrate_saved] at h
  unfold effWeight at *
  unfold smallCost
  linarith only [h]

theorem exceptional_log (bounds : PivotBounds s F G (effWeight p e)
    (fun x => (extraction x.mark p e:ℝ)) (exceptionalFloor p e)) (hp : p=2 ∨ p=3) :
    (e*gain s-smallCost s p e)*log p ≤
      (s.layers F G - effWeight p e*(log 2/6))*log p :=
  mul_le_mul_of_nonneg_right (bounds.exceptional hp) (log_nat_nonneg p)

end PivotBounds
end ErdosWoods.Comparison.Four.Spectral
