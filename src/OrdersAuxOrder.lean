import OrdersTensorPredict
import OrdersTensorPivots

/-! # Extend a predecessor order by reversing an unmarked alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {X R : Type} [Fintype X] [Fintype R] [LinearOrder R]
    {p : X → Finset X} {idx : X → ℕ} {d : X → ℝ}


def auxPast (p : X → Finset X) (i : X × R) : Finset (X × R) :=
  univ.filter fun j => (j.2 = i.2 ∧ j.1 ∈ p i.1) ∨ (j.1 = i.1 ∧ i.2 < j.2)

def auxRank (idx : X → ℕ) (i : X × R) :=
  idx i.1 + (univ.filter (fun j : R => i.2 < j)).card

theorem auxEarlier (hp : ∀ i j, j ∈ p i → idx j < idx i) (i j : X × R)
    (h : j ∈ auxPast p i) : auxRank idx j < auxRank idx i := by
  rcases (mem_filter.mp h).2 with ⟨he,hj⟩|⟨he,hj⟩
  · simp only [auxRank,he]
    exact Nat.add_lt_add_right (hp _ _ hj) _
  · simp only [auxRank,he]
    refine Nat.add_lt_add_left (card_lt_card ⟨?_,?_⟩) _
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,hj.trans (mem_filter.mp ha).2⟩
    · exact fun hh => lt_irrefl j.2
        (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,hj⟩))).2

theorem auxOrder (hp : ∀ i j, j ∈ p i → d i ≤ d j) (i j : X × R)
    (h : j ∈ auxPast p i) : d i.1 ≤ d j.1 := by
  rcases (mem_filter.mp h).2 with ⟨_,hj⟩|⟨he,_⟩
  · exact hp _ _ hj
  · rw [he]

def auxMatrix (M : Matrix X X (𝓞 K)) : Matrix (X × R) (X × R) (𝓞 K) :=
  Matrix.of fun i j => (1:Matrix R R (𝓞 K)) i.2 j.2 * M i.1 j.1

#print axioms auxEarlier
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
