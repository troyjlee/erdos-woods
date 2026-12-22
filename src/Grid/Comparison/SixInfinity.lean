module

public import Grid.Comparison.SixGamma
public import Grid.Comparison.SixSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endpoint formula for the archimedean quadratic fee

Within a single marked band the off-diagonal interaction has negative
sign. Reversing the order of the four endpoint terms implements this
sign while retaining a directed upper bound. Reflections include every
ordered pair, including the diagonal.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
namespace Infinity
open Real

noncomputable def F (x : ℚ) : ℝ := (x:ℝ) * log x
def lower (x : ℚ) : ℚ := x * (if 0 ≤ x then Directed.lo x else Directed.hi x)
def upper (x : ℚ) : ℚ := x * (if 0 ≤ x then Directed.hi x else Directed.lo x)

theorem F_bounds (x : ℚ) : (lower x:ℝ) ≤ F x ∧ F x ≤ (upper x:ℝ) := by
  unfold lower upper F
  rw [Rat.cast_mul,Rat.cast_mul]
  have h := Directed.bounds x
  split
  · have hn := show 0 ≤ (x:ℝ) by exact_mod_cast (‹0 ≤ x›)
    exact ⟨mul_le_mul_of_nonneg_left h.1 hn,mul_le_mul_of_nonneg_left h.2 hn⟩
  have hn : (x:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge (‹¬0 ≤ x›)
  exact ⟨mul_le_mul_of_nonpos_left h.2 hn,mul_le_mul_of_nonpos_left h.1 hn⟩

noncomputable def four (a b c d : ℚ) := F a - F b - F c + F d
def fourHi (a b c d : ℚ) := upper a - lower b - lower c + upper d

theorem four_upper (a b c d : ℚ) : four a b c d ≤ (fourHi a b c d:ℝ) := by
  unfold four fourHi
  push_cast
  exact add_le_add (sub_le_sub (sub_le_sub (F_bounds a).2 (F_bounds b).1)
    (F_bounds c).1) (F_bounds d).2

variable (I J : Segment)

noncomputable def diagonal : ℝ :=
  (I.order:ℝ)^2/4 * (F I.r - F I.l - F I.length - gammaFee * I.length)

def diagonalHi : ℚ :=
  (I.order:ℚ)^2/4 * (upper I.r - lower I.l - lower I.length - gammaLo * I.length)

theorem diagonal_upper (h : 0 ≤ I.length) : diagonal I ≤ (diagonalHi I:ℝ) := by
  unfold diagonal diagonalHi
  push_cast
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub (sub_le_sub (F_bounds I.r).2 (F_bounds I.l).1) (F_bounds I.length).1)
    (mul_le_mul_of_nonneg_right gamma_lower (by exact_mod_cast h))) (by positivity)

def separateVia {R : Type} [Zero R] (f : ℚ → ℚ → ℚ → ℚ → R) : R :=
  if J.B ≤ I.A then
    if I.index = J.index then f (J.l-I.l) (J.r-I.l) (J.l-I.r) (J.r-I.r)
    else f (J.r-I.l) (J.l-I.l) (J.r-I.r) (J.l-I.r)
  else 0

def reflectedVia {R : Type} (f : ℚ → ℚ → ℚ → ℚ → R) : R :=
  f (I.r+J.r) (I.l+J.r) (I.r+J.l) (I.l+J.l)

theorem separate_upper :
    separateVia I J four ≤ (separateVia (R:=ℚ) I J fourHi:ℝ) := by
  unfold separateVia
  split_ifs <;> first | exact four_upper _ _ _ _ | simp

noncomputable def interaction : ℝ :=
  (I.order:ℝ)*J.order/8 * (2 * separateVia I J four + reflectedVia I J four)

def interactionHi : ℚ :=
  (I.order:ℚ)*J.order/8 * (2 * separateVia I J fourHi + reflectedVia I J fourHi)

theorem interaction_upper : interaction I J ≤ (interactionHi I J:ℝ) := by
  unfold interaction interactionHi
  push_cast
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (separate_upper I J) (by norm_num))
      (four_upper _ _ _ _)) (by positivity)

noncomputable def fee (xs : List Segment) : ℝ :=
  (xs.map fun I => diagonal I + (xs.map (interaction I)).sum).sum

def feeHi (xs : List Segment) : ℚ :=
  (xs.map fun I => diagonalHi I + (xs.map (interactionHi I)).sum).sum

theorem fee_upper (s : Size) {k : ℕ} (hk : k = 1 ∨ k = 5) :
    fee (column s k) ≤ (feeHi (column s k):ℝ) := by
  unfold fee feeHi
  rw [rat_sum]
  apply map_bound
  intro i hi
  rw [Rat.cast_add,rat_sum]
  exact add_le_add (diagonal_upper i ((column_check s hk).2 _ hi).pos.le)
    (map_bound _ (fun j _ => interaction_upper i j))

noncomputable def total (s : Size) : ℝ := fee (column s 1) + fee (column s 5)
def totalHi (s : Size) : ℚ := feeHi (column s 1) + feeHi (column s 5)

theorem total_upper (s : Size) : total s ≤ (totalHi s:ℝ) := by
  unfold total totalHi
  rw [Rat.cast_add]
  exact add_le_add (fee_upper s (.inl rfl)) (fee_upper s (.inr rfl))

#print axioms total_upper
end Infinity
end ErdosWoods.Comparison.Four.Spectral
