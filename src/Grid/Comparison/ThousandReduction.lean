module

public import Grid.Comparison.ThousandMain
public import Grid.Comparison.SixCollect

/-!
# Reduction of four-term separation to the local volume comparison

The two-column normalization, archimedean fees, measured losses,
refunds, rational optimization, and finite search are combined here.
The hypothesis is the remaining row comparison, for all six ratios.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand
open Spectral
set_option exponentiation.threshold 1024

theorem power_of_rows (rows : AllRows) {y : ℕ} (hy : 0 < y) :
    y^1001 < blockRad y^1000 :=
  power rows.six hy

theorem one_sided_of_rows (rows : AllRows) {x y : ℕ} (hx : 0 < x) (hlt : x < y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y+i ∧ ¬p ∣ x+i :=
  one_sided rows.six hx hlt

theorem separates_of_rows (rows : AllRows) : Separates 4 := separates rows.six

#print axioms power_of_rows
#print axioms one_sided_of_rows
#print axioms separates_of_rows
end ErdosWoods.Comparison.Four.Thousand
