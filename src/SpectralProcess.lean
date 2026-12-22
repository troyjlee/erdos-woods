import SpectralUnitMoves

/-!
# Packet inputs and residual scalar outputs of a common splitting

We keep one selected space at grade zero. Every scalar output is
assigned an integer grade. Equal grades are independent so a later
operation can combine spaces at the same grade into one block.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
  {q : X → I → ℕ} {r : X → J → ℕ} {s : X → K → ℕ} {t : X → H → ℕ}

def position (l : J → ℤ) : κ ⊕ J → ℤ := Sum.elim (fun _ => 0) l

def prior (l : J → ℤ) (a b : κ ⊕ J) : Prop := position l b < position l a

structure Process (A : Scene E X ι) (B : Scene E X κ)
    (q : X → I → ℕ) (r : X → J → ℕ) where
  grade : J → ℤ
  move : Move (A.pair (packets E q)) (B.pair (packets E r)) (prior grade)
  unit : move.UnitVolume

namespace Process
variable (F : Process A B q r) (G : Process C D s t)

omit [Fintype κ] [Fintype μ] [Fintype J] [Fintype H] in
theorem parallel_order (l : J → ℤ) (m : H → ℤ) (a b : (κ ⊕ μ) ⊕ J ⊕ H) :
    splitRel (prior l) (prior m) (Equiv.sumSumSumComm κ μ J H a)
      (Equiv.sumSumSumComm κ μ J H b) → prior (Sum.elim l m) a b := by
  rcases a with ((i|i)|(i|i)) <;> rcases b with ((k|k)|(k|k)) <;>
    first | exact id | exact False.elim

def pair : Process (A.pair C) (B.pair D) (join q s) (join r t) where
  grade := Sum.elim F.grade G.grade
  move := (F.move.pair G.move).rename (names_pack_between A C q s) (names_pack_between B D r t)
    (parallel_order F.grade G.grade)
  unit := (F.unit.pair G.unit).rename _ _ _

#print axioms pair
end Process
end ErdosWoods.Comparison.Orders.Filtration
