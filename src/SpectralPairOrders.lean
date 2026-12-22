import SpectralAdjacent

/-!
# Simultaneous comparison on every scalar output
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

namespace Comparator
variable (r) (B)

omit [Fintype κ] [Fintype J] in
theorem flatten :
    (B.pair ((packets E r).pair (packets E s))).Names (B.pair (packets E (join r s)))
      (Equiv.refl _) := by
  rw [packets_pair]
  exact Scene.names_self _

def stack := (Move.identity B (fun _ _ => False)).pair (graded E r s)

omit [Fintype κ] [Fintype J] in
theorem ordered (l : J → ℤ) (i j : κ ⊕ J ⊕ J) :
    splitRel (fun _ _ => False) singlePair i j → prior (finer l) i j := by
  rcases i with i|i <;> rcases j with j|j
  all_goals first | exact False.elim | exact finer_pair l i j

def allPairs (l : J → ℤ) : Move (B.pair (packets E (join r s)))
    (B.pair (packets E (join (small r s) (large r s)))) (prior (finer l)) :=
  (stack B r s).rename (flatten B r s) (flatten B _ _) (ordered l)

theorem unit_all (l : J → ℤ) : (allPairs B r s l).UnitVolume :=
  ((Move.unit_identity B _).pair (graded_unit E r s)).rename _ _ _

theorem bound_all (l : J → ℤ) (w : AbsoluteValue E ℝ) : (allPairs B r s l).Bounded w 2 := by
  have h := (Move.bounded_identity B (fun _ _ => False)).pair (graded_control r s w)
  rw [max_eq_right (one_le_two (α:=ℝ))] at h
  exact h.rename (flatten B r s) (flatten B _ _) (ordered l)

abbrev stage (l : J → ℤ) := position (κ:=κ) (oldGrade l)

theorem same_in (x : X) (l : J → ℤ) (i j : κ ⊕ J ⊕ J)
    (h : ((allPairs B r s l).T x).M i j ≠ 0) : stage l i = stage l j := by
  change ((stack B r s).T x).M i j ≠ 0 at h
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · exact old_in r s (E:=E) x l i j h

theorem same_out (l : J → ℤ) (i j : κ ⊕ J ⊕ J)
    (h : (allPairs B r s l).L i j ≠ 0) : stage l i = stage l j := by
  change (stack B r s).L i j ≠ 0 at h
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · exact old_out r s (E:=E) l i j h

omit [Fintype κ] [Fintype J] in
theorem fine_range (l : J → ℤ) (i : κ ⊕ J ⊕ J) :
    2 * stage l i ≤ position (finer l) i ∧ position (finer l) i ≤ 2 * stage l i + 1 := by
  rcases i with i|i|i <;> simp [stage,position,oldGrade,finer]

theorem respects (l : J → ℤ) : Move.Respects (prior (oldGrade l)) (allPairs B r s l) := by
  intro x i j k m hi ho hm
  change stage l k < stage l j at ho
  rw [← same_in B r s x l i j hi,same_out B r s l k m hm] at ho
  unfold prior
  have := fine_range l i
  have := fine_range l m
  omega

#print axioms respects
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
