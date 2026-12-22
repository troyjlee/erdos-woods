module

public import Grid.Comparison.SixContact
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Shared columns at ordinary primes

For each selected prime and high band we supply a single predecessor
covering the entire band. A reversal pairs the nonzero coefficients
modulo p. In the negative case we first clear the Laurent denominator.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset

structure Shift where
  p : ℕ
  step : ℕ
  low : ℕ
  swap : Bool
  deriving DecidableEq, Repr

namespace Shift

def q (w : Shift) := w.p ^ w.step
def left (w : Shift) := if w.swap then w.low*w.q else 0
def right (w : Shift) := if w.swap then 0 else w.low*w.q

/-- Index on the reversed polynomial matching the monomial at r. -/
def mirror (w : Shift) (x : Slot) (r : ℕ) :=
  (12*x.i + w.right - (x.k+w.left))/12 - r

def matchesAt (w : Shift) (x : Slot) (r : ℕ) : Prop :=
  let j := w.mirror x r
  j ≤ x.i ∧ w.mirror x j = r ∧ x.coeff j % w.p = x.coeff r % w.p ∧
    w.left + (x.k + 12*r) = w.right + 12*(x.i-j)

def compatible (w : Shift) (x : Slot) : Prop :=
  ∀ r ∈ x.indices, x.coeff r % w.p ≠ 0 → w.matchesAt x r

/-- The final equality checks the next Taylor coefficient only in
the cases where the measured prime is also credited. -/
def Valid (x : Slot) (w : Shift) : Prop :=
  5 ≤ w.p ∧ w.p.Prime ∧ 0 < w.step ∧ (w.low = 1 ∨ w.low = 5) ∧
  (x.k ≠ 1 ∨ x.i ≠ 0) ∧ w.q*w.low ≤ x.a ∧ x.b ≤ w.q*(12-w.low) ∧
  (w.left+x.k) % 12 = w.right % 12 ∧ w.compatible x ∧
  (x.order < w.q → x.high x.order ≡ x.low x.order [MOD w.p])

instance (x : Slot) (w : Shift) : Decidable (w.Valid x) := by
  unfold Valid compatible matchesAt
  infer_instance

variable {x : Slot} {w : Shift}

def support (x : Slot) (p : ℕ) := (range (x.i+1)).filter (fun r => x.coeff r % p ≠ 0)

theorem compatible.matching (h : w.compatible x) {r : ℕ} (hr : r ∈ support x w.p) :
    w.matchesAt x r :=
  h r (List.mem_range.mpr (mem_range.mp (mem_filter.mp hr).1)) (mem_filter.mp hr).2

theorem compatible.paired (h : w.compatible x) {r : ℕ} (hr : r ∈ support x w.p) :
    w.mirror x r ∈ support x w.p := by
  have hm := h.matching hr
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm.1),
    hm.2.2.1.trans_ne (mem_filter.mp hr).2⟩

variable {R : Type*} [CommRing R]

theorem shift_sum (x : Slot) (p : ℕ) [CharP R p] (a : R) (u : ℕ → R) :
    a * (∑ r ∈ range (x.i+1), (x.coeff r:R) * u r) =
      ∑ r ∈ support x p, a * ((x.coeff r:R) * u r) := by
  rw [mul_sum]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro r hr hn
  have hz : x.coeff r % p = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hr,h⟩)
  rw [CharP.cast_eq_mod R p (x.coeff r),hz,Nat.cast_zero,zero_mul,mul_zero]

theorem compatible.identity [CharP R w.p] (h : w.compatible x) (u : R) :
    u^w.left * (u^x.k * x.direct (u^12)) = u^w.right * x.reversed (u^12) := by
  unfold Slot.direct Slot.reversed Slot.evaluate
  rw [← mul_assoc,shift_sum x w.p,shift_sum x w.p]
  refine sum_bij' (fun r _ => w.mirror x r) (fun r _ => w.mirror x r)
    (fun _ hr => h.paired hr) (fun _ hr => h.paired hr)
    (fun _ hr => (h.matching hr).2.1) (fun _ hr => (h.matching hr).2.1) ?_
  intro r hr
  have hm := h.matching hr
  have c : (x.coeff (w.mirror x r):R) = x.coeff r := by
    rw [CharP.cast_eq_mod R w.p (x.coeff (w.mirror x r)),hm.2.2.1,
      ← CharP.cast_eq_mod R w.p (x.coeff r)]
  have he := congrArg (fun n : ℕ => u^n) hm.2.2.2
  simp only [pow_add,pow_mul] at he
  simp only [c,id_eq]
  linear_combination (x.coeff r:R) * he

end Shift
end ErdosWoods.Comparison.Four.Spectral
