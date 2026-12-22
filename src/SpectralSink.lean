import SpectralEnds

/-!
# Isolating an earlier or later block for a scalar sink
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

def side (d : Bool) (i j : κ ⊕ ν) := i.isLeft = d ∧ j.isLeft = !d

namespace Grade
variable (d : Bool) (l : J → ℤ)

def flank (j : J) := if d then l j - ↑(gap l) - 1 else l j + ↑(gap l) + 1

theorem flank_mono {i j : J} (h : l i < l j) : flank d l i < flank d l j := by
  cases d <;> simp [flank,h]

omit [Fintype κ] in
theorem flank_prior {i j : κ ⊕ J} (h : side d i j) : prior (flank d l) i j := by
  rcases i with i|i <;> rcases j with j|j <;> cases d <;>
    simp [side,prior,position,flank] at h ⊢
  · have := bound l j
    omega
  · have := bound l i
    omega

end Grade

omit [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] in
theorem block_side (L : Matrix ι κ E) (M : Matrix ν μ E) {i : ι ⊕ ν} {j : κ ⊕ μ}
    (h : (Matrix.fromBlocks L 0 0 M) i j ≠ 0) : i.isLeft = j.isLeft := by
  rcases i with i|i <;> rcases j with j|j <;> first | rfl | exact False.elim (h rfl)

namespace Process
variable {d : Bool} (Q : Move A (B.pair C) (side d)) (G : Process C (blank E X) q r)

omit [Fintype κ] [Fintype ν] [Fintype I] in
theorem across (d : Bool) (i j : κ ⊕ ν ⊕ I) :
    splitRel (side d) (fun _ _ => False) ((Equiv.sumAssoc κ ν I).symm i)
      ((Equiv.sumAssoc κ ν I).symm j) → side d i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> first | exact id | exact False.elim

def separate (q : X → I → ℕ) :
    Move (A.pair (packets E q)) (B.pair (C.pair (packets E q))) (side d) :=
  (Q.pair (Move.identity (packets E q) (fun _ _ => False))).rename
    (Scene.names_self _) (Scene.names_assoc _ _ _) (across d)

def bank (B : Scene E X κ) (d : Bool) :
    Move (B.pair (C.pair (packets E q))) (B.pair (packets E r))
      (prior (Grade.flank d G.grade)) :=
  ((Move.identity B (fun _ _ => False)).pair G.dispose).weaken (by
    rintro (i|i) (j|j) h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact Grade.flank_mono d G.grade (i:=j) (j:=i) h)

theorem bank_respects (B : Scene E X κ) (d : Bool) :
    Move.Respects (side d) (G.bank B d) := by
  intro x i j k l hT h hL
  have he := block_side (1 : Matrix κ κ E) (G.dispose.T x).M (i:=i) (j:=j) hT
  have hf := block_side (1 : Matrix κ κ E) G.dispose.L (i:=k) (j:=l) hL
  exact Grade.flank_prior d G.grade ⟨he.trans h.1, hf.symm.trans h.2⟩

def finish (h : Q.UnitVolume) : Process A B q r where
  grade := Grade.flank d G.grade
  move := (separate Q q).trans (G.bank B d) (G.bank_respects B d)
  unit := by
    have hu : (separate Q q).UnitVolume :=
      (h.pair (Move.unit_identity _ _)).rename _ _ _
    have hv : (G.bank B d).UnitVolume :=
      ((Move.unit_identity B _).pair G.unit_dispose).weaken _
    exact hu.trans hv _

#print axioms finish
end Process
end ErdosWoods.Comparison.Orders.Filtration
