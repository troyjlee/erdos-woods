import SpectralMinMax

/-!
# Input and output of a vector of scalar lines

Source and sink on the unchanged profile use only a permutation
of coordinates. A different change of rows will be needed on the
final symmetric block.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}

omit [Fintype ι] [Fintype κ] in
theorem Scene.names_comm (A : Scene E X ι) (B : Scene E X κ) :
    (A.pair B).Names (B.pair A) (Equiv.sumComm κ ι) where
  order := by rintro x (i|i) <;> rfl
  rows := by intro x; ext (i|i) (j|j) <;> rfl

namespace Process
variable (E) (q : X → ι → ℕ)

def fresh : Process (blank E X) (packets E q) q (voidOrder X) where
  grade := Empty.elim
  move := (Move.identity _ (fun _ _ => False)).rename (Scene.names_self _)
    (Scene.names_comm _ _) (fun _ _ => False.elim)
  unit := (Move.unit_identity _ _).rename _ _ _

def residual : Process (packets E q) (blank E X) (voidOrder X) q where
  grade := fun _ => 0
  move := (Move.identity _ (fun _ _ => False)).rename (Scene.names_self _)
    (Scene.names_comm _ _) (fun _ _ => False.elim)
  unit := (Move.unit_identity _ _).rename _ _ _

def discard (f : X → ι → ℕ) :
    Process (packets E q) (blank E X) (join f (voidOrder X))
      (join (Comparator.small q f) (Comparator.large q f)) :=
  (Comparator.keep E q f).serial (residual E _)

#print axioms discard
end Process
end ErdosWoods.Comparison.Orders.Filtration
