module

public import Grid.Comparison.SixOutside
public import Grid.Comparison.SixIntegralLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From pivot inequalities to a local contribution

A reading has one channel on each order-one interval and the sum of
the two channels on the inner interval. The flag charge is paid once
per column. Its two copies combine to h log(2)/6 in this normalization.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real
noncomputable section

structure Reading where
  one : Slot → ℝ → ℝ
  two : ℝ → ℝ

def Reading.net (s : Size) (p e : ℕ) (r : Reading) : ℝ :=
  (s.layers r.one r.two - effWeight p e * (log 2 / 6)) * log p

def Reading.Valid (s : Size) (p : ℕ) (j : Row) (v : Site) (r : Reading) : Prop :=
  if v.1 = 0 then
    PivotBounds s r.one r.two 0 (shiftCredit p 0) (unmeasuredFloor j p v.2)
  else if 5 ≤ p then
    PivotBounds s r.one r.two v.1 (shiftCredit p v.1) ((v.1:ℝ)-1)
  else
    PivotBounds s r.one r.two (effWeight p v.1)
      (fun x => (extraction x.mark p v.1:ℝ)) (exceptionalFloor p v.1)

theorem effWeight_zero (p : ℕ) : effWeight p 0 = 0 := by
  unfold effWeight deficit
  split_ifs <;> norm_num

theorem effWeight_large {p : ℕ} (h : 5 ≤ p) (e : ℕ) : effWeight p e = (e:ℝ) := by
  simp [effWeight,deficit,show p ≠ 2 by omega,show p ≠ 3 by omega]

variable {s : Size} {p y : ℕ} {j : Row} {r : Reading}

theorem Reading.Valid.compact {v : Site} (h : r.Valid s p j v) (hp : p.Prime) :
    ((v.1:ℝ)*gain s - localLoss s j p v)*log p +
      (primeShare s p - measured p v * correction s p) ≤ r.net s p v.1 := by
  unfold Valid at h
  unfold net measured localLoss
  by_cases he : v.1 = 0
  · rw [ite_eq_left he] at h
    simp only [he,effWeight_zero,Nat.cast_zero,lt_self_iff_false,and_false,
      ↓reduceIte,zero_mul,sub_zero,zero_sub,neg_mul]
    linarith only [h.unmeasured]
  rw [ite_eq_right he] at h ⊢
  by_cases hl : 5 ≤ p
  · rw [ite_eq_left hl] at h
    rw [ite_eq_left hl,ite_eq_left (show 5 ≤ p ∧ 0 < v.1 from ⟨hl,Nat.pos_of_ne_zero he⟩),
      Nat.cast_one,one_mul,effWeight_large hl]
    exact h.measured (Nat.pos_of_ne_zero he)
  have small : p = 2 ∨ p = 3 := by have := small_or_large hp; omega
  rw [ite_eq_right hl] at h
  simp only [hl,↓reduceIte,false_and,Nat.cast_zero,zero_mul,primeShare_small s (lt_of_not_ge hl),
    sub_zero,add_zero]
  exact h.exceptional_log small

/-- Pointwise target after summing the flag heights. -/
def needed (s : Size) (y : ℕ) (j : Row) (p : ℕ) : ℝ :=
  gain s * ((((Row.ratio y j).exponents p).1:ℝ) * log p) + primeShare s p - spent s y j p

theorem Reading.Valid.bound (h : r.Valid s p j ((Row.ratio y j).exponents p))
    (hp : p.Prime) : needed s y j p ≤ r.net s p ((Row.ratio y j).exponents p).1 := by
  unfold needed spent refundAt
  linarith only [h.compact hp]

#print axioms Reading.Valid.bound
end
end ErdosWoods.Comparison.Four.Spectral
