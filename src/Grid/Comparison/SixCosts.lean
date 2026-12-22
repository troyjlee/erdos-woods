module

public import Grid.Comparison.SixPrimes
public import Grid.Comparison.FourWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Costs at a single prime in the six-row comparison

All bounds in a calibration have the same scale. The height is rounded
down. The cost, refund and local losses are rounded up. Keeping the order
of the six rows explicit also keeps the two exceptional square denominators
apart from their negative counterparts.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

structure Calibration where
  cut : ℕ
  height : ℕ
  cost : ℕ
  refund : ℕ
  twelfth : ℕ
  two1 : ℕ
  two2 : ℕ
  two3 : ℕ
  twoRest : ℕ
  three1 : ℕ
  threeRest : ℕ
  measured : List ℕ

namespace Calibration

/-- An entry for e=0 is unused. Continue the last entry as an upper
bound for measured losses beyond the end of the list. -/
def L (C : Calibration) (e : ℕ) : ℕ :=
  if e = 0 then 0 else C.measured.getD (min (e-1) (C.measured.length-1)) 0

def V (C : Calibration) (e : ℕ) : ℕ :=
  if e = 0 then 0 else C.twelfth * (12-e)

/-- The six measured small-prime charges from section 14. -/
def exceptional (C : Calibration) (p e : ℕ) : ℕ :=
  if p = 2 then
    if e = 1 then C.two1 else if e = 2 then C.two2 else if e = 3 then C.two3 else C.twoRest
  else if e = 1 then C.three1 else C.threeRest

/-- Unmeasured charges at 2 and 3. The cap is in twelfths. -/
def special (C : Calibration) (p : ℕ) (j : Row) (s : Site) : ℕ :=
  if s.1 = 0 then
    if s.2 = 0 then C.twelfth * 6
    else C.twelfth * ((if p = 3 then 18 else if j.square then 12 else 24) - s.2)
  else C.exceptional p s.1

def loss (C : Calibration) (p : ℕ) (j : Row) (s : Site) : ℕ :=
  if 5 ≤ p then C.L s.1 + C.V s.2 else C.special p j s

/-- The cancellation of 3 is charged only in the two outside rows. -/
def adjusted (C : Calibration) (p : ℕ) (v : ℕ → ℕ) (j : Row) : ℕ :=
  C.loss p j (places p v j) + if j.outside then C.height * removed p v else 0

/-- A finite comparison suffices to make the clamped table decreasing. -/
def Decreasing (C : Calibration) : Prop :=
  ∀ e ∈ List.range C.measured.length, C.L (e+2) ≤ C.L (e+1)

instance (C : Calibration) : Decidable C.Decreasing := by
  unfold Decreasing
  infer_instance

variable {C : Calibration} {a b : ℕ}

theorem Decreasing.subseq (h : C.Decreasing) (ha : 0 < a) (ab : a ≤ b) : C.L b ≤ C.L a := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b ab ih =>
    apply le_trans _ ih
    by_cases low : b-1 < C.measured.length
    · have hb := h (b-1) (List.mem_range.mpr low)
      rwa [show b-1+2 = b+1 by omega, show b-1+1 = b by omega] at hb
    simp only [L, ite_eq_right (by omega : b ≠ 0), ite_eq_right (by omega : b+1 ≠ 0),
      min_eq_right (by omega : C.measured.length-1 ≤ b+1-1),
      min_eq_right (by omega : C.measured.length-1 ≤ b-1)]
    exact le_rfl

theorem V_subseq (C : Calibration) (ha : 0 < a) (ab : a ≤ b) : C.V b ≤ C.V a := by
  simp only [V, ite_eq_right (by omega : a ≠ 0), ite_eq_right (by omega : b ≠ 0)]
  exact Nat.mul_le_mul_left _ (by omega)

end Calibration

/-- Weights on the six rows in the order (a,a,b,c,b,c). -/
structure Weights where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Weights

def apply (w : Weights) (f : Row → ℕ) : ℕ :=
  w.a * (f .left + f .right) + w.b * (f .first + f .second) +
    w.c * (f .firstNeg + f .secondNeg)

def total (w : Weights) := 2 * (w.a + w.b + w.c)
def degree (w : Weights) := 2*w.a + 4*w.b + 4*w.c
def peak (w : Weights) := max (w.a+w.b) (w.b+w.c)

def ordinary (w : Weights) (C : Calibration) (i e : ℕ) : ℕ :=
  if i = 0 ∨ i = 3 then (w.a+w.b)*C.L e + (w.a+w.c)*C.V e
  else w.b*(C.V (2*e) + C.L e) + w.c*(C.L (2*e) + C.V e)

theorem apply_mono {u v : Row → ℕ} (w : Weights) (h : ∀ j, u j ≤ v j) :
    w.apply u ≤ w.apply v :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h .left) (h .right)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h .first) (h .second))))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h .firstNeg) (h .secondNeg)))

theorem ordinary_eq (w : Weights) (C : Calibration) {i p : ℕ} (hi : i < 4)
    (hp : 5 ≤ p) (e : ℕ) :
    w.apply (C.adjusted p (single i e)) = w.ordinary C i e := by
  have l : C.L 0 = 0 := by simp [Calibration.L]
  have v : C.V 0 = 0 := by simp [Calibration.V]
  have hn : p ≠ 3 := by omega
  interval_cases i <;>
    norm_num [apply, Calibration.adjusted, Calibration.loss, hp, Row.outside, places, remaining,
      removed, single, hn, ordinary, l, v] <;> ring

theorem ordinary_anti (w : Weights) {C : Calibration} (h : C.Decreasing)
    {a b : ℕ} (ha : 0 < a) (ab : a ≤ b) (i : ℕ) :
    w.ordinary C i b ≤ w.ordinary C i a := by
  have l := h.subseq ha ab
  have v := C.V_subseq ha ab
  unfold ordinary
  split
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul_left _ v)
  have ld := h.subseq (by omega : 0 < 2*a) (Nat.mul_le_mul_left 2 ab)
  have vd := C.V_subseq (by omega : 0 < 2*a) (Nat.mul_le_mul_left 2 ab)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add vd l))
    (Nat.mul_le_mul_left _ (Nat.add_le_add ld v))

end Weights
end ErdosWoods.Comparison.Four.Spectral
