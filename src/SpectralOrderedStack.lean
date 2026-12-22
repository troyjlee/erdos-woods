import SpectralGraphRows

/-!
# Determinant of the graph matrix for any chosen row order
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Matrix NumberField
variable {I R E : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
  [Field E] (Y : I → R → 𝓞 E)

def sumEquality : DecidableEq (I ⊕ R) := inferInstance

theorem stack_any_det [d : DecidableEq (I ⊕ R)] :
    (stack Y 1).det = 1 := by
  rw [Subsingleton.elim d (sumEquality (I:=I) (R:=R))]
  exact stack_det Y 1 det_one

#print axioms stack_any_det

end ErdosWoods.Comparison.Orders.Metric
