module

public import Grid.Comparison.DirectedLog
public import Grid.Comparison.SixCatalog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary-prime losses of section 13

The rational expression for the measured loss is its elementary
antiderivative evaluated on the positive part of the tent. The same
expression applies even when the tent does not reach the band edges.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real

namespace Size

def number : Size → ℕ
  | .n8 => 8
  | .n16 => 16
  | .n32 => 32
  | .n50 => 50

def width : Size → ℚ
  | .n8 => 11/4
  | .n16 => 2
  | .n32 => 5/4
  | .n50 => 9/10

def cut : Size → ℕ
  | .n8 => 36
  | _ => 72

theorem width_bounds (s : Size) : (9:ℚ)/10 ≤ s.width ∧ s.width ≤ 11/4 := by
  cases s <;> decide +kernel

end Size

/-- Natural scale shared by all entries of the published catalog here. -/
def factor : ℕ := 10^12

def vol (a b : ℚ) : ℚ := 1/a - 1/b

def mass2 (s : Size) : ℚ := vol (6-s.width) (6+s.width)

def radius (s : Size) (e : ℕ) : ℚ := min s.width (6/e)

def linearPart (d : ℚ) (e : ℕ) : ℚ :=
  (1-e)*vol (6-d) 6 + (1+e)*vol 6 (6+d)

def mainRatio (d : ℚ) : ℚ := 36/(36-d*d)

noncomputable def measuredCost (s : Size) (e : ℕ) : ℝ :=
  let d := radius s e
  (linearPart d e:ℝ) + (e:ℝ)/6 * log (mainRatio d)

def measuredUpper (s : Size) (e : ℕ) : ℚ :=
  let d := radius s e
  linearPart d e + (e:ℚ)/6 * Directed.hi (mainRatio d)

theorem measured_upper (s : Size) (e : ℕ) : measuredCost s e ≤ (measuredUpper s e:ℝ) := by
  unfold measuredCost measuredUpper
  push_cast
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Directed.bounds _).2 (by positivity))

theorem tail_formula (s : Size) {e : ℕ} (h : 7 ≤ e) :
    measuredCost s e = (e:ℝ)/6 * log (1+1/((e:ℝ)^2-1)) := by
  have hp : (7:ℚ) ≤ e := by exact_mod_cast h
  have he : 0 < (e:ℚ) := by linarith
  have lt : 6 / (e:ℚ) ≤ s.width := by
    apply le_trans _ (Size.width_bounds s).1
    rw [div_le_iff₀ he]
    linarith
  have ne : 6 - 6/(e:ℚ) ≠ 0 := by linarith [(Size.width_bounds s).2]
  have nz : 6 + 6/(e:ℚ) ≠ 0 := by positivity
  have f : linearPart (6/(e:ℚ)) e = 0 := by
    unfold linearPart vol
    field_simp [show (e:ℚ)-1 ≠ 0 by linarith]
    ring
  have a : 36 - 6/(e:ℚ)*(6/(e:ℚ)) ≠ 0 := by
    nlinarith [(Size.width_bounds s).2,mul_self_nonneg (6/(e:ℚ)),show 0 < 6/(e:ℚ) by positivity]
  have b : (e:ℚ)^2 - 1 ≠ 0 := by nlinarith
  have q : mainRatio (6/(e:ℚ)) = 1+1/((e:ℚ)^2-1) := by
    unfold mainRatio
    rw [div_eq_iff a]
    field_simp [b]
    ring
  unfold measuredCost radius
  rw [min_eq_right lt]
  simp only [f,q]
  push_cast
  ring

theorem tail_bound (s : Size) {e : ℕ} (h : 7 ≤ e) :
    measuredCost s e ≤ 1 / (6*((e:ℝ)-1)) := by
  have hp : (7:ℝ) ≤ e := by exact_mod_cast h
  have a : 0 < (e:ℝ)^2-1 := by nlinarith
  have b : 0 < (e:ℝ)-1 := by linarith
  rw [tail_formula s h]
  have l := log_le_sub_one_of_pos (show (0:ℝ) < 1+1/((e:ℝ)^2-1) by positivity)
  rw [add_sub_cancel_left] at l
  apply le_trans (mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ e/6))
  field_simp
  nlinarith

def LossChecks (s : Size) (C : Calibration) : Prop :=
  C.cut = s.cut ∧ 7 ≤ C.measured.length ∧
  (factor:ℚ)*mass2 s ≤ 12*C.twelfth ∧
  factor ≤ 6*C.measured.length*C.L C.measured.length ∧
  ∀ i ∈ List.range C.measured.length, (factor:ℚ)*measuredUpper s (i+1) ≤ C.L (i+1)

instance (s : Size) (C : Calibration) : Decidable (LossChecks s C) := by
  unfold LossChecks
  infer_instance

end ErdosWoods.Comparison.Four.Spectral
