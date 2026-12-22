module

public import Grid.Comparison.FourCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The six rational parameters for four consecutive integers

We store the absolute numerator, denominator and the positive difference
from the numerator with its sign. These are the six rows of section 6
of Hexagon 2612.04228v2. Cancelling 3 on both outside rows is essential.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

inductive Row where
  | left | right | first | firstNeg | second | secondNeg
  deriving DecidableEq, Repr

structure Ratio where
  a : ℕ
  b : ℕ
  z : ℕ
  neg : Bool
  deriving DecidableEq, Repr

def Ratio.Primitive (r : Ratio) : Prop :=
  0 < r.a ∧ 0 < r.b ∧ 0 < r.z ∧ r.a.Coprime r.b ∧
    (if r.neg then r.z = r.b + r.a else r.b = r.z + r.a)

def Ratio.value (r : Ratio) : ℚ :=
  (if r.neg then -(r.a : ℚ) else (r.a : ℚ)) / r.b

def divisor (y : ℕ) := if 3 ∣ y then 3 else 1

namespace Row

def ratio (y : ℕ) : Row → Ratio
  | left => ⟨3 / divisor y, (y+3) / divisor y, y / divisor y, false⟩
  | right => ⟨3 / divisor y, y / divisor y, (y+3) / divisor y, true⟩
  | first => ⟨1,(y+1)^2,y*(y+2),false⟩
  | firstNeg => ⟨1,y*(y+2),(y+1)^2,true⟩
  | second => ⟨1,(y+2)^2,(y+1)*(y+3),false⟩
  | secondNeg => ⟨1,(y+1)*(y+3),(y+2)^2,true⟩

def outside : Row → Bool
  | left | right => true
  | _ => false

def square : Row → Bool
  | first | second => true
  | _ => false

def degree (j : Row) : ℕ := if j.outside then 1 else 2

variable {y : ℕ}

theorem primitive (hy : 0 < y) (j : Row) : (ratio y j).Primitive := by
  have f : (y+1)^2 = y*(y+2)+1 := by ring
  have s : (y+2)^2 = (y+1)*(y+3)+1 := by ring
  cases j with
  | left | right =>
    by_cases h : 3 ∣ y
    · simp [ratio, Ratio.Primitive, divisor, h]
      omega
    simp [ratio, Ratio.Primitive, divisor, h, hy]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr h
  | _ =>
    have hy₁ : 0 < y*(y+2) := by positivity
    have hy₂ : 0 < (y+1)*(y+3) := by positivity
    simp [ratio, Ratio.Primitive, f, s, hy₁, hy₂]

theorem square_denominator (y : ℕ) (j : Row) (h : j.square = true) :
    ∃ x : ℕ, (ratio y j).a = 1 ∧ (ratio y j).b = x^2 := by
  cases j <;> simp [square, ratio] at h ⊢

theorem denominator (y : ℕ) (j : Row) :
    y^j.degree ≤ (ratio y j).b * (if j.outside then divisor y else 1) := by
  cases j with
  | left | right =>
    by_cases h : 3 ∣ y <;> simp [degree,outside,ratio,divisor,h]
    omega
  | _ =>
    simp [degree,outside,ratio]
    nlinarith [Nat.zero_le y]

theorem relative (y : ℕ) (j : Row) :
    y * (ratio y j).a ≤ 3 * (ratio y j).b := by
  cases j with
  | left | right =>
    by_cases h : 3 ∣ y <;> simp [ratio,divisor,h] <;> omega
  | _ =>
    simp [ratio]
    nlinarith [Nat.zero_le y]

open Real

/-- A common size condition on y implies both requirements of Proposition 4. -/
def Ready (y cut : ℕ) : Prop := 3 * 2^41 ≤ y ∧ 3 * 2^cut ≤ y

theorem Ready.positive {cut : ℕ} (size : Ready y cut) : 0 < y := by
  have := size.1
  omega

theorem small {cut : ℕ} (size : Ready y cut) (j : Row) :
    2^cut * (ratio y j).a ≤ (ratio y j).b := by
  have a := Nat.mul_le_mul_right (ratio y j).a size.2
  rw [Nat.mul_assoc] at a
  exact Nat.le_of_mul_le_mul_left (a.trans (relative y j)) (by decide)

theorem tall {cut : ℕ} (size : Ready y cut) (j : Row) : 28 ≤ log (ratio y j).b := by
  have h : Ready y 41 := ⟨size.1,size.1⟩
  have bound : 2^41 ≤ (ratio y j).b :=
    (Nat.le_mul_of_pos_right _ (primitive size.positive j).1).trans (small h j)
  have l := log_le_log (by positivity : (0:ℝ) < 2^41)
    (by exact_mod_cast bound : (2:ℝ)^41 ≤ (ratio y j).b)
  rw [log_pow] at l
  push_cast at l
  linarith only [l,log_two_gt_d9]

def rescale (y : ℕ) (j : Row) : ℕ := if j.outside then divisor y else 1

theorem rescale_eq (y : ℕ) (j : Row) :
    j.rescale y = if j.outside ∧ 3 ∣ y then 3 else 1 := by
  unfold rescale divisor
  split_ifs <;> simp_all

theorem log_denominator (hy : 0 < y) (j : Row) :
    j.degree * log y ≤ log (ratio y j).b + log (j.rescale y) := by
  have pos := (primitive hy j).2.1
  have pd : 0 < j.rescale y := by rw [rescale_eq]; split <;> decide
  have l := log_le_log (by positivity : (0:ℝ) < (y:ℝ)^j.degree)
    (by exact_mod_cast denominator y j :
      (y:ℝ)^j.degree ≤ (ratio y j).b * (j.rescale y:ℝ))
  rwa [log_pow,log_mul (by positivity) (by positivity)] at l

end Row

open Real

/-- The difference between log b and log Z costs at most 10^(-10). -/
theorem Ratio.log_difference {r : Ratio} (hr : r.Primitive)
    (small : 2^36 * r.a ≤ r.b) :
    log r.b - log r.z ≤ 1 / 10^10 := by
  obtain ⟨ha,hb,hz,_,eq⟩ := hr
  have a : 10^10 * r.b ≤ (10^10 + 1) * r.z := by
    split at eq <;> omega
  have b : (10:ℝ)^10 * r.b ≤ (10^10 + 1) * (r.z:ℝ) := by exact_mod_cast a
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity : (0:ℝ) < r.b / (r.z:ℝ))).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [b]

end ErdosWoods.Comparison.Four.Spectral
