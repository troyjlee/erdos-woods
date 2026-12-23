module

public import Grid.Comparison.PercentPower
public import Grid.Comparison.ScreenBound

/-!
# The four-term radical bound and one-sided separation

The numerical inputs begin just after the direct kernel screen.
The CRT certificates discharge all the bounded searches. Only the six
spectral estimates for the four calibrations are assumed here.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Thousand
open Spectral
set_option exponentiation.threshold 1024

theorem one_sided (h : SixInput catalog) {x y : ℕ}
    (hx : 0 < x) (lt : x < y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y+i ∧ ¬p ∣ x+i := by
  have hy := hx.trans lt
  by_contra! all
  have supp : Supported 4 y (y-x) := by
    intro i hi p hp hd
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hd (all i hi p hp hd)
  have dv : blockRad y ∣ y-x := by
    simpa [Finset.prod_range_succ,blockRad] using (supported_iff_rad_dvd hy).mp supp
  have bigger : Passes y := ⟨hy,power h hy⟩
  have := bigger.lt_rad.trans_le (Nat.le_of_dvd (by omega) dv)
  omega

theorem separates (h : SixInput catalog) : Separates 4 :=
  separates_of_powers (k:=1000) fun _ hy => ⟨hy,power h hy⟩

#print axioms power
#print axioms one_sided
#print axioms separates
end ErdosWoods.Comparison.Four.Thousand
