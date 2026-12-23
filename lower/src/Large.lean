import Large.Bound
import Large.Wheel
import Large.ScreenChecks

/-!
# The finite three-position bound for the larger start

At most one start up to 2^56 can have a given ordered triple of supports.
-/

set_option autoImplicit false
namespace ErdosWoods.Three

open Comparison.ThreeRange

theorem radical_through_56 {y : ℕ} (hy : 0 < y) (hi : y ≤ 2^56) :
    y ≤ tripleRad y :=
  checked.bound tiny_wheel big_wheel hy hi

theorem larger_start {x y : ℕ} (hi : max x y ≤ 2^56)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : x = y := by
  rcases lt_trichotomy x y with lt|eq|gt
  · exact equal_of_bound (radical_through_56 (by omega) ((le_max_right _ _).trans hi))
      lt.le same
  · exact eq
  exact (equal_of_bound (radical_through_56 (by omega) ((le_max_left _ _).trans hi))
    gt.le (fun i h => (same i h).symm)).symm

theorem larger_gt {x y : ℕ} (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : 2^56 < y :=
  lt_of_not_ge fun h => lt.ne (larger_start (max_le (lt.le.trans h) h) same)

#print axioms radical_through_56
#print axioms larger_start
#print axioms larger_gt

end ErdosWoods.Three
