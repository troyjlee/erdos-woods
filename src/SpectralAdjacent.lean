import SpectralChoose

/-!
# Two adjacent grades for each scalar comparison

The lower row of a comparator can precede only its own upper
row at the old grade. The active block remains at grade zero.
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
variable (E) (r)

def finer (l : J → ℤ) : J ⊕ J → ℤ :=
  Sum.elim (fun j => 2*l j) (fun j => 2*l j + 1)

def oldGrade (l : J → ℤ) : J ⊕ J → ℤ := Sum.elim l l

def singlePair (i j : J ⊕ J) := ∃ a, i = inr a ∧ j = inl a

def graded : Move ((packets E r).pair (packets E s))
    ((packets E (small r s)).pair (packets E (large r s))) singlePair where
  L := fromBlocks 1 (-1) 0 1
  T x := compare E (r x) (s x)
  regular x := (unit E _ _).regular
  leading x := by
    let P := mask E (r x) (s x)
    let I := (1 : Matrix J J E)
    change ∀ i j, ¬singlePair i j →
      (fromBlocks I I (-P) (I-P) * fromBlocks I 0 0 I *
        fromBlocks I (-I) 0 I) i j = (fromBlocks I 0 0 I) i j
    unfold I
    rw [fromBlocks_one,Matrix.mul_one,fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,Matrix.mul_neg,neg_neg,add_zero,neg_add_cancel,
      add_sub_cancel]
    rintro (i|i) (j|j) h <;> simp [singlePair,Matrix.one_apply] at h ⊢
    simp [P,mask,h,Ne.symm]

theorem graded_unit : (graded E r s).UnitVolume := fun _ => unit E _ _

variable {E}
theorem graded_control (w : AbsoluteValue E ℝ) : (graded E r s).Bounded w 2 :=
  move_bound w r s

omit [Fintype J] in
theorem finer_pair (l : J → ℤ) (i j : J ⊕ J) (h : singlePair i j) :
    finer l j < finer l i := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact lt_add_one _

theorem old_in (x : X) (l : J → ℤ) (i j : J ⊕ J)
    (hne : ((graded E r s).T x).M i j ≠ 0) : oldGrade l i = oldGrade l j := by
  rcases i with i|i <;> rcases j with j|j <;> by_cases he : i = j
  all_goals first | subst j; rfl | simp [graded,compare,mask,he] at hne

theorem old_out (l : J → ℤ) (i j : J ⊕ J)
    (hne : (graded E r s).L i j ≠ 0) : oldGrade l i = oldGrade l j := by
  rcases i with i|i <;> rcases j with j|j <;> by_cases he : i = j
  all_goals first | subst j; rfl | simp [graded,he] at hne

#print axioms graded_unit
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
