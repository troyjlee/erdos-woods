import SelectedNullCanopy

/-!
# One binary tree for marked, pure and companion packets

The first group has the prescribed full height Z. Split the
remaining branch in two. One half carries null tiles. The other
half has a separate depth for the bounded differences.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical

def twoDepth (a l b : ℕ) : ℕ → Shape
  | 0 => .fork (complete (a+l)) (complete b)
  | k+1 => .fork (complete (k+l)) (twoDepth a l b k)

abbrev Parts (a l b k : ℕ) :=
  Fin ((2^k-1)*2^l) ⊕ Fin (2^a * 2^l) ⊕ Fin (2^b)

private def step (a l b k : ℕ) :
    (Fin (2^(k+l)) ⊕ Parts a l b k) ≃ Parts a l b (k+1) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by
      have hp : 0 < 2^k := by positivity
      rw [pow_add,← add_mul,pow_succ]
      congr 1; omega))) (Equiv.refl _))

def parts (a l b : ℕ) : (k : ℕ) → (twoDepth a l b k).Leaf ≃ Parts a l b k
  | 0 =>
    have : IsEmpty (Fin ((2^0-1)*2^l)) := by simp
    (Equiv.sumCongr ((completeLeaves (a+l)).trans (finCongr (pow_add ..)))
      (completeLeaves b)).trans (Equiv.emptySum (Fin ((2^0-1)*2^l)) _).symm
  | k+1 => (Equiv.sumCongr (completeLeaves (k+l)) (parts a l b k)).trans (step a l b k)

def partDepth (a l b k : ℕ) : Parts a l b k → ℕ :=
  Sum.elim (fun _ => k+l) (Sum.elim (fun _ => k+1+(a+l)) (fun _ => k+1+b))

theorem two_depth (a l b k : ℕ) (i : (twoDepth a l b k).Leaf) :
    (twoDepth a l b k).depth i = partDepth a l b k (parts a l b k i) := by
  induction k with
  | zero =>
    rcases (show (complete (a+l)).Leaf ⊕ (complete b).Leaf from i) with j|j
    · change (complete (a+l)).depth j + 1 = 1 + (a+l)
      rw [complete_depth,add_comm]
    · change (complete b).depth j + 1 = 1 + b
      rw [complete_depth,add_comm]
  | succ k ih =>
    rcases (show (complete (k+l)).Leaf ⊕ (twoDepth a l b k).Leaf from i) with j|j
    · change (complete (k+l)).depth j + 1 = (k+1)+l
      rw [complete_depth,Nat.succ_add]
    · change (twoDepth a l b k).depth j + 1 = _
      rw [ih]
      change _ = partDepth _ _ _ _ (step a l b k (.inr (parts a l b k j)))
      rcases parts a l b k j with h|h|h
      · exact (Nat.succ_add k l).symm
      · exact (Nat.succ_add (k+1) (a+l)).symm
      · exact (Nat.succ_add (k+1) b).symm

#print axioms two_depth
end ErdosWoods.Comparison.Orders.Null
