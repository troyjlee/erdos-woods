import FourTerms
import SpectralRows
import Grid.Comparison.PercentPower

/-! # Four consecutive integers at exponent 101/100 -/

set_option autoImplicit false
namespace ErdosWoods
open Comparison

theorem four_percent {y : ℕ} (hy : 0 < y) : y^101 < Four.blockRad y^100 :=
  (Four.Thousand.percent Orders.spectralHeight.rows.six hy).2

#print axioms four_percent
end ErdosWoods
