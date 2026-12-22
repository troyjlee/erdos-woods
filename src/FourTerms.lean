import SpectralGlobal
import Grid.Comparison.ThousandReduction

/-!
# Four positions from the spectral input

The radical estimate uses the product of the distinct primes in the
four consecutive integers. The separation statement at the end is
valid for all natural starts, including zero, under the explicit
spectral hypothesis.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace ErdosWoods.Comparison.Orders
open Four

theorem SpectralHeight.radical (h : SpectralHeight) {y : ℕ} (hy : 0 < y) :
    y^1001 < blockRad y^1000 :=
  Thousand.power_of_rows h.rows hy

theorem SpectralHeight.one_sided (h : SpectralHeight) {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y+i ∧ ¬p ∣ x+i :=
  Thousand.one_sided_of_rows h.rows hx lt

theorem SpectralHeight.separates (h : SpectralHeight) : Separates 4 :=
  Thousand.separates_of_rows h.rows

theorem SpectralHeight.four (h : SpectralHeight) (x y : ℕ)
    (same : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) : x = y :=
  (all_starts_iff_separates (by decide : 2 ≤ 4)).mpr h.separates x y same

theorem SpectralTests.four (tests : SpectralTests) (x y : ℕ)
    (same : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) : x = y :=
  tests.height.four x y same

/-- The only hypothesis here concerns the six explicit global sums. -/
theorem BenchmarkBound.four (upper : BenchmarkBound) (x y : ℕ)
    (same : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) : x = y :=
  upper.height.four x y same

theorem RowTransfer.separates (h : RowTransfer) : Separates 4 :=
  h.height.separates

theorem RowTransfer.four (h : RowTransfer) (x y : ℕ)
    (same : ∀ i < 4, (x+i).primeFactors = (y+i).primeFactors) : x = y :=
  h.height.four x y same

#print axioms RowTransfer.separates
#print axioms RowTransfer.four
#print axioms BenchmarkBound.four
#print axioms SpectralHeight.radical
#print axioms SpectralHeight.four
#print axioms SpectralTests.four
end ErdosWoods.Comparison.Orders
