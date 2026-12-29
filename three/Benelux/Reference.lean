import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! Independent statements for the large-height Benelux inequality. -/

set_option autoImplicit false
set_option exponentiation.threshold 5000
namespace MeanScaleReference

def abc_bound_strong : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b c : ℕ}, 0 < a → 0 < b → a + b = c → a.Coprime b →
    2^(2^(2^n:ℕ):ℕ) ≤ c → c^31 ≤ ((a*b*c).primeFactors.prod id)^37

def witness : Prop :=
  ∀ {a b : ℕ}, 0 < a → a < b → 2^4107 < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id) ≤
      (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y=z ∧ x.Coprime y ∧
      b^31 ≤ (2*z)^37 ∧ ((x*y*z).primeFactors.prod id)^37 < z^31

def reduced_gap_lt : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (2 * 2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) <
      min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id)

def exception_bound : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    b^31 < (2 * 2^(2^(2^n:ℕ):ℕ))^37

def above_cutoff : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    (2 * 2^(2^(2^n:ℕ):ℕ))^37 ≤ b^31 →
    (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) ≤
      min (b.primeFactors.erase 2 |>.prod id) ((b+1).primeFactors.erase 2 |>.prod id)

def finite_exceptions : Prop :=
  {u : ℕ × ℕ | 0 < u.1 ∧ u.1 < u.2 ∧
    u.1.primeFactors = u.2.primeFactors ∧
    (u.1+1).primeFactors = (u.2+1).primeFactors ∧
    min (u.2.primeFactors.erase 2 |>.prod id) ((u.2+1).primeFactors.erase 2 |>.prod id) <
      (∏ p ∈ (u.2-u.1).primeFactors.filter (fun p => ¬p ∣ u.2 ∧ ¬p ∣ u.2+1), p)}.Finite

def remaining : Prop :=
  ∀ {n : ℕ}, 152 ≤ n → ∀ {a b : ℕ}, 0 < a → a < b →
    a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
    min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p) <
      (∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p) →
    let r := min (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    let q := max (∏ p ∈ b.primeFactors.erase 2, p) (∏ p ∈ (b+1).primeFactors.erase 2, p)
    1000000000 < b ∧ b^31 < (2*2^(2^(2^n : ℕ) : ℕ))^37 ∧
    2*r^3 < b ∧ 2*r*(r+2)*q ≤ b-a ∧
    (∀ i < 2, 1 < (a+i).primeFactors.card ∧
      ∀ m k : ℕ, m ≠ 0 ∨ k ≠ 0 → (a+i)^m ≠ (b+i)^k) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^3 ∧ ¬ b+1 ∣ (a+1)^4)

end MeanScaleReference
