import SpectralMove

/-!
# The determinant paid by the triangular lift
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
open ErdosWoods.Comparison.Orders.Symmetric
variable {β : Type} [LinearOrder β] [Fintype β] [Fintype ι] {N : β → ℕ}
  {q : X → ι → ℕ} {o : X → Column N → ℕ} {P : X → β → Pairing E}
  (F : Move (packets E q) (blocks o P) earlier) (x : X)

theorem Move.lift_volume (j : ℕ) (hj : 0 < j) :
    ((F.lift x).layer j hj).C.det = (F.T x).volume j := rfl

#print axioms Move.lift_volume
end ErdosWoods.Comparison.Orders.Filtration
