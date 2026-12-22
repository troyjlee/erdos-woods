import SpectralPairOrders

/-!
# Sort all scalar outputs against a simultaneous set of companion inputs
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix Comparator
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ X I J : Type}
  [Fintype ι] [Fintype κ] [Fintype I] [Fintype J]
  {A : Scene E X ι} {B : Scene E X κ}
  {q : X → I → ℕ} {r : X → J → ℕ} (s : X → J → ℕ)
  {w : AbsoluteValue E ℝ} {d : ℝ}

namespace Process
variable (F : Process A B q r)

omit [Fintype κ] [Fintype J] in
theorem duplicate_order (l : J → ℤ) (i j : κ ⊕ J ⊕ J) :
    splitRel (prior l) (fun _ _ => False) ((Equiv.sumAssoc κ J J).symm i)
      ((Equiv.sumAssoc κ J J).symm j) → prior (oldGrade l) i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> first | exact id | exact False.elim

def bundleRows : Move (A.pair (packets E (join q s)))
    (B.pair (packets E (join r s))) (prior (oldGrade F.grade)) :=
  (F.move.pair (Move.identity (packets E s) (fun _ _ => False))).rename
    (names_pack_assoc _ _ _) (names_pack_assoc _ _ _) (duplicate_order F.grade)

omit [Fintype κ] in
theorem unit_bundleRows : (F.bundleRows s).UnitVolume :=
  (F.unit.pair (Move.unit_identity _ _)).rename _ _ _

def sortPairs : Process A B (join q s) (join (small r s) (large r s)) where
  grade := finer F.grade
  move := (F.bundleRows s).trans (allPairs B r s F.grade) (respects B r s F.grade)
  unit := (F.unit_bundleRows s).trans (unit_all B r s F.grade) _

theorem Bounded.sortPairs {F : Process A B q r} (h : F.Bounded w d) :
    (F.sortPairs s).Bounded w (d*2) := by
  have ha : F.move.Bounded w d := h
  have hb := ha.pair (Move.bounded_identity (w:=w) (packets E s) (fun _ _ => False))
  rw [max_eq_left (Controls.one h)] at hb
  have hx : (F.bundleRows s).Bounded w d := hb.rename _ _ _
  exact hx.trans (bound_all B r s F.grade w) (respects B r s F.grade)

#print axioms sortPairs
#print axioms Bounded.sortPairs
end Process

namespace Recipe
variable (F : Recipe A B) (b : X → F.Out → ℕ)

def sortPairs := Recipe.ofProcess (F.process.sortPairs b)

@[simp] theorem sorted_inputs (f : (X → ℕ) → ℝ) :
    (F.sortPairs b).inputs f = F.inputs f + tally b f := tally_join _ _ _

@[simp] theorem sorted_outputs (f : (X → ℕ) → ℝ) :
    (F.sortPairs b).outputs f = tally (small F.output b) f + tally (large F.output b) f :=
  tally_join _ _ _

theorem sorted_bound (h : F.Bounded w d) : (F.sortPairs b).Bounded w (d*2) :=
  Process.Bounded.sortPairs _ h

end Recipe
end ErdosWoods.Comparison.Orders.Filtration
