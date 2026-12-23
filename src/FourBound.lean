import PercentBound
import FourTerms
import SpectralRows

/-!
# Four consecutive sets of prime divisors determine the start

The spectral bounds apply to a single positive starting point. The final
uniqueness theorem also allows zero, using the entry at offset one.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace ErdosWoods
open Comparison Comparison.Orders

theorem four_radical {y : ℕ} (hy : 0 < y) :
    y^1001 < Four.blockRad y ^ 1000 :=
  spectralHeight.radical hy

theorem four_one_sided {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y+i ∧ ¬p ∣ x+i :=
  spectralHeight.one_sided hx lt

theorem separates_four : Separates 4 := rowTransfer.separates

/-- The four-position upper bound, with no restrictions on the two starts. -/
theorem four_explicit :
    ∀ x y : ℕ, (∀ i < 4, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  rowTransfer.four

theorem erdos_woods_via_four :
    ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y →
      (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  ⟨4,separates_four⟩

#print axioms four_radical
#print axioms four_one_sided
#print axioms separates_four
#print axioms four_explicit
#print axioms erdos_woods_via_four
end ErdosWoods
