import Mathlib.Data.Nat.Squarefree

/-! Independent statements for the kernel check, using only natural numbers
and mathlib's finite sets of prime divisors. -/

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace FourReference

def four_explicit : Prop :=
  ∀ x y : ℕ, (∀ i < 4, (x + i).primeFactors = (y + i).primeFactors) → x = y

def four_radical : Prop :=
  ∀ {y : ℕ}, 0 < y →
    y ^ 1001 < ((y * (y + 1) * (y + 2) * (y + 3)).primeFactors.prod id) ^ 1000

def four_one_sided : Prop :=
  ∀ {x y : ℕ}, 0 < x → x < y →
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y + i ∧ ¬ p ∣ x + i

def separates_four : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    (∀ i < 4, (x + i).primeFactors = (y + i).primeFactors) → x = y

def erdos_woods_via_four : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y →
    (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y

def four_percent : Prop :=
  ∀ {y : ℕ}, 0 < y →
    y ^ 101 < ((y * (y + 1) * (y + 2) * (y + 3)).primeFactors.prod id) ^ 100

end FourReference
