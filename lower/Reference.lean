import Mathlib.Data.Nat.Squarefree

/-! Statements of the three bounds in terms of prime factor sets only. -/

set_option autoImplicit false
namespace LargeReference.Three

def radical_through_56 : Prop :=
  ∀ {y : ℕ}, 0 < y → y ≤ 2^56 → y ≤ (y*(y+1)*(y+2)).primeFactors.prod id

def larger_start : Prop :=
  ∀ {x y : ℕ}, max x y ≤ 2^56 →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y

def larger_gt : Prop :=
  ∀ {x y : ℕ}, x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → 2^56 < y

end LargeReference.Three
