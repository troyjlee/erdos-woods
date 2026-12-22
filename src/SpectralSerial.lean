import SpectralExtend

/-!
# Serial composition of packet operations

New packets join the input. The new scalar outputs are inserted
between the old earlier and later blocks. Every level of the composite
still has determinant of square one.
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

namespace Process
variable (F : Process A B q r) (G : Process B C s t)

omit [Fintype κ] [Fintype J] [Fintype K] in
theorem waiting (l : J → ℤ) (i j : (κ ⊕ K) ⊕ J) :
    splitRel (prior l) (fun _ _ => False) (Scene.lastSwap κ J K i)
      (Scene.lastSwap κ J K j) → prior l i j := by
  rcases i with ((i|i)|i) <;> rcases j with ((j|j)|j) <;> first | exact id | exact False.elim

def add_inputs (s : X → K → ℕ) :
    Move (A.pair (packets E (join q s))) ((B.pair (packets E s)).pair (packets E r))
      (prior F.grade) :=
  (F.move.pair (Move.identity (packets E s) (fun _ _ => False))).rename
    (names_pack_assoc _ _ _) (Scene.names_swap _ _ _) (waiting F.grade)

omit [Fintype κ] [Fintype J] in
theorem unit_add_inputs (s : X → K → ℕ) : (F.add_inputs s).UnitVolume :=
  (F.unit.pair (Move.unit_identity _ _)).rename _ _ _

def staged :
    Move (B.pair (packets E s)) (C.pair (packets E t))
      (below (position G.grade)) := G.move

def run : Move (A.pair (packets E (join q s)))
    ((C.pair (packets E t)).pair (packets E r))
    (below (Grade.insert (position G.grade) F.grade)) :=
  (F.add_inputs s).trans (G.staged.extend (packets E r) F.grade)
    (G.staged.respects_extend _ _)

theorem unit_run : (F.run G).UnitVolume := by
  have hg : G.staged.UnitVolume := G.unit
  exact (F.unit_add_inputs s).trans (hg.extend _ _) _

def nextGrade : H ⊕ J → ℤ :=
  Sum.elim G.grade (Grade.shift (position (κ:=ν) G.grade) ∘ F.grade)

omit [Fintype J] in
theorem order_run (i j : ν ⊕ H ⊕ J) :
    below (Grade.insert (position G.grade) F.grade) ((Equiv.sumAssoc ν H J).symm i)
      ((Equiv.sumAssoc ν H J).symm j) → prior (F.nextGrade G) i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> exact id

def serial : Process A C (join q s) (join t r) where
  grade := F.nextGrade G
  move := (F.run G).rename (Scene.names_self _) (names_pack_assoc _ _ _) (F.order_run G)
  unit := (F.unit_run G).rename _ _ _

#print axioms serial
end Process
end ErdosWoods.Comparison.Orders.Filtration
