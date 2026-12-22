module

public import Grid.Comparison.ThousandData

/-!
# Numerical checks for the exponent 1001/1000

The first lower endpoint follows the proved interval ending at
25729^4 - 3. There are 33 bounded intervals and one unbounded interval.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand
open Spectral

set_option exponentiation.threshold 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def start : ℕ := 25729^4 - 2
def bands := entries.map Entry.band

theorem valid : Band.valid 1000 start bands = true := by decide +kernel

theorem count : bands.length = 34 ∧ (bands.filter (fun b => b.g != 0)).length = 33 := by
  decide +kernel

theorem fits : checked catalog start entries = true := by decide +kernel

def Search : Prop := Band.Covered start bands

theorem late (h : SixInput catalog) (search : Search) {y : ℕ} (hy : start ≤ y) :
    PassesAt 1000 y := bound (by decide) fits valid h search hy

#print axioms late
end ErdosWoods.Comparison.Four.Thousand
