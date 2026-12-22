module

public import Grid.Comparison.SixBandChecks
public import Grid.Comparison.SixMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exceptional measured losses

At 2 the weight reduction saturates at three, and the common power at
the fourth case. At 3 both saturate at the second case. The expressions
below cap the *index* of the power used, without bounding the valuation.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

def extraction (m : Mark) (p e : ℕ) : ℕ :=
  if p = 2 then
    if e = 1 then m.s21 else if e = 2 then m.s22 else if e = 3 then m.s23 else m.s24
  else if e = 1 then m.s31 else m.s32

def saved (s : Size) (p e : ℕ) : ℚ :=
  (s.slots.map fun x => x.mass s * (extraction x.mark p e:ℚ)).sum

/-- Loss of weight at a measured prime (including the ordinary case). -/
def deficit (p e : ℕ) : ℚ :=
  if p = 2 then (min e 3:ℕ) else if p = 3 then min (e:ℚ) (3/2) else 0

theorem deficit_nonneg (p e : ℕ) : 0 ≤ deficit p e := by
  unfold deficit
  split_ifs <;> positivity

def surcharge (s : Size) (p e : ℕ) : ℚ :=
  if e = 1 then mass2 s / ((p:ℚ)-1) else 0

noncomputable def smallCost (s : Size) (p e : ℕ) : ℝ :=
  (deficit p e:ℝ)*gain s + surcharge s p e - saved s p e

def smallUpper (s : Size) (p e : ℕ) : ℚ :=
  deficit p e * gainHi s + surcharge s p e - saved s p e

theorem small_upper (s : Size) (p e : ℕ) : smallCost s p e ≤ (smallUpper s p e:ℝ) := by
  unfold smallUpper smallCost
  push_cast
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (gain_bounds s).2
    (by exact_mod_cast deficit_nonneg p e)) le_rfl) le_rfl

def SmallCheck (s : Size) (C : Calibration) (p e : ℕ) : Prop :=
  (factor:ℚ)*smallUpper s p e ≤ C.exceptional p e

def SmallChecks (s : Size) (C : Calibration) : Prop :=
  SmallCheck s C 2 1 ∧ SmallCheck s C 2 2 ∧ SmallCheck s C 2 3 ∧
    SmallCheck s C 2 4 ∧ SmallCheck s C 3 1 ∧ SmallCheck s C 3 2

instance (s : Size) (C : Calibration) : Decidable (SmallChecks s C) := by
  unfold SmallChecks SmallCheck
  infer_instance

theorem SmallChecks.at_two {s : Size} {C : Calibration} (h : SmallChecks s C)
    (e : ℕ) (he : 0 < e) : SmallCheck s C 2 e := by
  by_cases a : e = 1
  · exact a.symm ▸ h.1
  by_cases b : e = 2
  · exact b.symm ▸ h.2.1
  by_cases c : e = 3
  · exact c.symm ▸ h.2.2.1
  have d := h.2.2.2.1
  simp only [SmallCheck,smallUpper,saved,extraction,deficit,surcharge,Calibration.exceptional,
    ↓reduceIte,a,b,c,min_eq_right (by omega : 3 ≤ e),min_eq_right (by decide : 3 ≤ 4),
    show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide] at d ⊢
  exact d

theorem SmallChecks.at_three {s : Size} {C : Calibration} (h : SmallChecks s C)
    (e : ℕ) (he : 0 < e) : SmallCheck s C 3 e := by
  by_cases a : e = 1
  · exact a.symm ▸ h.2.2.2.2.1
  have b : (2:ℚ) ≤ e := by exact_mod_cast (by omega : 2 ≤ e)
  have d := h.2.2.2.2.2
  simp only [SmallCheck,smallUpper,saved,extraction,deficit,surcharge,Calibration.exceptional,
    ↓reduceIte,a,min_eq_right (by linarith : (3:ℚ)/2 ≤ e),min_eq_right (by decide +kernel : (3:ℚ)/2 ≤ 2),
    show (3:ℕ) ≠ 2 by decide,show (2:ℕ) ≠ 1 by decide,Nat.cast_ofNat] at d ⊢
  exact d

end ErdosWoods.Comparison.Four.Spectral
