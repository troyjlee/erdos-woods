import SpectralJoinedRows
import SpectralPairedBasis
import SpectralMixedBasis

/-!
# The rows of the two completed bases
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open Finset Matrix NumberField
open ErdosWoods.Comparison.Orders.Metric
open scoped Classical
variable {R K : Type} [Fintype R] [LinearOrder R] [Field K] [NumberField K]
   {Z : Type} [AddCommGroup Z] [Module (𝓞 K) Z]
   (M N : Matrix R R (𝓞 K)) (x y : R → Z)

omit [NumberField K] in
theorem completed_rows :
    applyRows (fromBlocks M N 0 1) (Sum.elim x y) =
      Sum.elim (applyRows M x + applyRows N y) y := by
  funext i
  cases i <;> simp [applyRows,Fintype.sum_sum_type,Matrix.one_apply,ite_smul]

omit [NumberField K] in
theorem reverse_rows :
    applyRows (Paired.extend (N*M)) (Sum.elim y x) =
      Sum.elim (coupled N (applyRows M x) y) x := by
  rw [Paired.extend,completed_rows,rows_mul,coupled,add_comm]
  rw [show applyRows (1 : Matrix R R (𝓞 K)) y = y by
    funext i
    simp [applyRows,Matrix.one_apply,ite_smul]]

omit [NumberField K] in
theorem mixed_rows :
    applyRows (Mixed.extend M) (Sum.elim x y) = Sum.elim (applyRows M (x+y)) y := by
  rw [Mixed.extend,completed_rows,rows_plus]

#print axioms reverse_rows
#print axioms mixed_rows

end ErdosWoods.Comparison.Orders.Tree.Polar
