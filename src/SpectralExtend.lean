import SpectralGrade

/-!
# Carrying earlier and later scalars through a new splitting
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

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem keeps_right (M : Matrix ι κ E) {i : ι ⊕ J} {j : κ ⊕ J}
    (h : (Matrix.fromBlocks M 0 0 (1 : Matrix J J E)) i j ≠ 0) :
    (∀ a, i = inr a → j = inr a) ∧ (∀ a, j = inr a → i = inr a) := by
  rcases i with i|i <;> rcases j with j|j
  · simp
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · have e : i = j := by
      by_contra ne
      exact h (Matrix.one_apply_ne ne)
    subst j
    simp

namespace Move
variable {m : κ → ℤ} (F : Move A B (below m)) (U : Scene E X J) (l : J → ℤ)

def extend : Move (A.pair U) (B.pair U) (below (Grade.insert m l)) :=
  (F.pair (identity U fun _ _ => False)).weaken (by
    rintro (i|i) (j|j) h
    · exact h
    all_goals exact False.elim h)

theorem UnitVolume.extend {F : Move A B (below m)} (h : F.UnitVolume) :
    (F.extend U l).UnitVolume :=
  (h.pair (unit_identity U _)).weaken _

theorem respects_extend : Respects (prior l) (F.extend U l) := by
  intro x i j k h he hr hf
  have ht := keeps_right (J:=J) (F.T x).M (i:=i) (j:=j) he
  have hu := keeps_right (J:=J) F.L (i:=k) (j:=h) hf
  exact Grade.embed m l ⟨ht.2,ht.1⟩ hu hr

#print axioms respects_extend
end Move
end ErdosWoods.Comparison.Orders.Filtration
