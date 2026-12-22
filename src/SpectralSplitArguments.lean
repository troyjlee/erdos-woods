import SpectralRemoveOriginal
import SpectralProjectEndpoints

/-!
# Separate the original and auxiliary contributions of a matched row
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset Matrix
open scoped Classical
open Sweep (see)
variable {X Y R D : Type} [Fintype R] [CommRing D]
variable (x : R → X → D) (y : R → Y → D) (M N C : Matrix R R D)

def fromLeft (Y : Type) (x : R → X → D) (i : R) (a : X × Y) := x i a.1
def fromRight (X : Type) (y : R → Y → D) (i : R) (a : X × Y) := y i a.2

theorem apply_left :
    applyRows M (fromLeft Y x) = fromLeft Y (applyRows M x) := by
  funext i z
  simp only [applyRows,fromLeft,Finset.sum_apply,Pi.smul_apply]

theorem apply_right :
    applyRows M (fromRight X y) = fromRight X (applyRows M y) := by
  funext i z
  simp only [applyRows,fromRight,Finset.sum_apply,Pi.smul_apply]

theorem split_arguments (i : R) :
    applyRows C (coupled N (applyRows M (fromLeft Y x)) (fromRight X y)) i =
      joined (applyRows C (applyRows N (applyRows M x)) i) (applyRows C y i) := by
  rw [coupled,rows_plus,apply_left x M,apply_left,apply_left,apply_right]
  rfl

variable [LinearOrder R] {Z : Type} [CommRing Z] (π : D →+* Z)

theorem split_residues (B : Matrix R R Z) (i : R) :
    applyRows B (reduceRows π (coupled N (applyRows M (fromLeft Y x)) (fromRight X y))) i =
      joined (applyRows B (reduceRows π (applyRows N (applyRows M x))) i)
        (applyRows B (reduceRows π y) i) := by
  rw [reduce_coupled,reduce_apply,reduce_apply,reduce_apply]
  exact split_arguments (reduceRows π x) (reduceRows π y) (π.mapMatrix M)
    (π.mapMatrix N) B i

#print axioms split_residues

end ErdosWoods.Comparison.Orders.Tree.Polar
