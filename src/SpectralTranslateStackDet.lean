import SpectralTranslatedMatrix
import SpectralOrderedStack

/-!
# Determinants with arbitrary equality instances on the sum of indices
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical
variable {E R I : Type} [Field E] [NumberField E] [Fintype I] [Fintype R]
  [DecidableEq I] [DecidableEq R] (σ : Gal(E/ℚ)) (Y : I → R → 𝓞 E)
  (B : Matrix R R (𝓞 E))

theorem translate_stack_det [d : DecidableEq (I ⊕ R)] (hB : B.det = 1) :
    (σ • stack Y B).det = 1 := by
  let f := MulSemiringAction.toRingEquiv (Gal(E/ℚ)) (𝓞 E) σ
  change (f.mapMatrix (stack Y B)).det = 1
  rw [←f.map_det,Subsingleton.elim d (sumEquality (I:=I) (R:=R))]
  exact (congrArg f (stack_det Y B hB)).trans (map_one f)

#print axioms translate_stack_det

end ErdosWoods.Comparison.Orders.Metric
