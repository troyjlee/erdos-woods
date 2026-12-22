module

public import Grid.Comparison.SixMarks
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Taylor coefficients of the evaluation marks

Separate the two positive terms in F to do all the large checks over
natural numbers. In the high contact cases we only test the amount
of divisibility needed to preserve the claimed extraction. The bound
on the next Taylor index handles the entire unchecked tail.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

/-- Compute the binomial coefficient without a Pascal recursion. -/
def binom (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n-j).factorial) else 0

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

namespace Slot

def indices (x : Slot) := List.range (x.i+1)
def coeff (x : Slot) (r : ℕ) : ℕ := x.mark.coeff.getD r 0

def taylor (x : Slot) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  (x.indices.map fun r => x.coeff r * binom (f r) j).sum

def ordinary (x : Slot) := x.taylor id
def reciprocal (x : Slot) := x.taylor (fun r => x.i-r)
def high (x : Slot) := x.taylor (fun r => 12*r+x.k)
def low (x : Slot) := x.taylor (fun r => 12*(x.i-r))

def shape (x : Slot) : Prop :=
  0 < x.coeff 0 ∧ x.mark.coeff.length = x.i+1 ∧
  ∀ r ∈ List.range x.i, x.coeff (r+1) ≤ 4096*x.coeff r

/-- Test that p^n divides the term after multiplying by (t-1)^j. -/
def common (x : Slot) (p e n : ℕ) : Prop :=
  ∀ j ∈ x.indices, p^(n-e*j) ∣ x.ordinary j ∧ p^(n-e*j) ∣ x.reciprocal j

def vanishes (x : Slot) : Prop :=
  ∀ j ∈ List.range x.order, x.high j = x.low j

/-- For e large, the extra b*i powers are supplied by the contact
of the principal root beyond the weight. Here b is 2 at 2 and 1 at 3. -/
def extra (x : Slot) (p b n : ℕ) : Prop :=
  n ≤ b*x.i + b*(x.i+2) ∧ ∀ j ∈ List.range (x.i+2),
    x.high (x.order+j) ≡ x.low (x.order+j) [MOD p^(n-b*x.i-b*j)]

def saves (x : Slot) : Prop :=
  x.common 2 1 x.mark.s21 ∧ x.common 2 2 x.mark.s22 ∧
  x.common 2 3 x.mark.s23 ∧ x.common 2 4 x.mark.s24 ∧
  x.common 3 1 x.mark.s31 ∧ x.common 3 2 x.mark.s32

def Checks (x : Slot) : Prop :=
  x.shape ∧ x.vanishes ∧ x.saves ∧ x.extra 2 2 x.mark.s24 ∧ x.extra 3 1 x.mark.s32

instance (x : Slot) : Decidable x.Checks := by
  unfold Checks shape vanishes saves extra common
  infer_instance

end Slot

end ErdosWoods.Comparison.Four.Spectral
