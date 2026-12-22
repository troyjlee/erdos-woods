import OrdersAngles

/-!
# Binary trees and dyadic packet shares

The two-level family used for the archimedean dispersion consists of a full
tree with one terminal replaced by a second full tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open OAI.NumberTheory.Beal Cone
open scoped Classical

variable {η : ℝ}

inductive Shape
| leaf
| fork (l r : Shape)

namespace Shape

def Leaf : Shape → Type
  | leaf => Unit
  | fork l r => l.Leaf ⊕ r.Leaf

instance leafFintype : (s : Shape) → Fintype s.Leaf
  | leaf => inferInstanceAs (Fintype Unit)
  | fork l r =>
    letI := leafFintype l
    letI := leafFintype r
    inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

def depth : (s : Shape) → s.Leaf → ℕ
  | leaf, _ => 0
  | fork l r, i => Sum.elim (fun a => depth l a + 1) (fun b => depth r b + 1) i

def height : Shape → ℕ
  | leaf => 0
  | fork l r => max l.height r.height + 1

variable {l r : Shape}

theorem sum_fork {M : Type} [AddCommMonoid M] (f : (fork l r).Leaf → M) :
    ∑ i, f i = ∑ a : l.Leaf, f (.inl a) + ∑ b : r.Leaf, f (.inr b) :=
  Fintype.sum_sum_type (f : l.Leaf ⊕ r.Leaf → M)

theorem depth_le (s : Shape) (i : s.Leaf) : s.depth i ≤ s.height := by
  induction s with
  | leaf => exact le_rfl
  | fork l r L R =>
    rcases (show l.Leaf ⊕ r.Leaf from i) with a|b
    · exact Nat.succ_le_succ ((L a).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((R b).trans (le_max_right _ _))

def share (s : Shape) (i : s.Leaf) := (1 / 2 : ℝ) ^ s.depth i

theorem kraft (s : Shape) : ∑ i, s.share i = 1 := by
  induction s with
  | leaf =>
    change (∑ _ : Unit, (1/2 : ℝ)^0) = 1
    simp
  | fork l r L R =>
    rw [sum_fork]
    change (∑ a, (1 / 2 : ℝ) ^ (l.depth a + 1)) +
      ∑ b, (1 / 2 : ℝ) ^ (r.depth b + 1) = 1
    unfold share at L R
    simp only [pow_succ, ← Finset.sum_mul, L, R]
    norm_num

def complete : ℕ → Shape
  | 0 => leaf
  | d+1 => fork (complete d) (complete d)

def bloom : ℕ → ℕ → Shape
  | 0, m => complete m
  | d+1, m => fork (complete d) (bloom d m)

theorem complete_height (d : ℕ) : (complete d).height = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [complete,height,ih]

theorem complete_depth (d : ℕ) (a : (complete d).Leaf) : (complete d).depth a = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases (show (complete d).Leaf ⊕ (complete d).Leaf from a) with i|i <;>
      exact congrArg Nat.succ (ih i)

def completeLeaves : (d : ℕ) → (complete d).Leaf ≃ Fin (2^d)
  | 0 => finOneEquiv.symm
  | d+1 => (Equiv.sumCongr (completeLeaves d) (completeLeaves d)).trans
      (finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega)))

abbrev Labels (d m : ℕ) := Fin (2^d-1) ⊕ Fin (2^m)

private def step (d m : ℕ) :
    (Fin (2^d) ⊕ Labels d m) ≃ Labels (d+1) m :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by
      have : 0 < 2^d := by positivity
      rw [pow_succ]
      omega))) (Equiv.refl _))

def bloomLeaves : (d m : ℕ) → (bloom d m).Leaf ≃ Labels d m
  | 0, m => (completeLeaves m).trans (Equiv.emptySum (Fin 0) _).symm
  | d+1, m =>
    (Equiv.sumCongr (completeLeaves d) (bloomLeaves d m)).trans
      (step d m)

theorem bloom_height (d m : ℕ) : (bloom d m).height = d+m := by
  induction d with
  | zero => simp [bloom,complete_height]
  | succ d ih => rw [bloom,height,complete_height,ih]; omega

def labelDepth (d m : ℕ) : Labels d m → ℕ := Sum.elim (fun _ => d) (fun _ => d+m)

theorem bloom_depth (d m : ℕ) (a : (bloom d m).Leaf) :
    (bloom d m).depth a = labelDepth d m (bloomLeaves d m a) := by
  induction d with
  | zero =>
    change (complete m).depth a = 0 + m
    rw [Nat.zero_add]; exact complete_depth m a
  | succ d ih =>
    rcases (show (complete d).Leaf ⊕ (bloom d m).Leaf from a) with i|i
    · exact congrArg Nat.succ (complete_depth d i)
    · change (bloom d m).depth i + 1 = labelDepth _ _ _
      rw [ih]
      change _ = labelDepth (d+1) m (step d m (.inr (bloomLeaves d m i)))
      cases bloomLeaves d m i
      · rfl
      · exact (Nat.succ_add d m).symm

#print axioms kraft
#print axioms bloom_depth
end Shape
end ErdosWoods.Comparison.Orders.Tree
