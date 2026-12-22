import OrdersDigits

/-!
# Arithmetic expansion relative to a prescribed residue word

A lifted residue word need not be the actual digits of x. Subtracting
that word and carrying yields a second word δ. At position j the
lift of δ is computable from the j-th prefix discrepancy and all
digits strictly below j, including their corrections.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree

open scoped Classical
variable {F D : Type} [Field F] [CommRing D] {N : ℕ}

namespace Digit
variable (p : Digit D F N)

theorem div_step (x : D) (a : F) :
    ∃ u, x = p.lift a + p.lift (p.red x - a) + p.pi*u := by
  obtain ⟨u,hu⟩ := (p.kernel (x - (p.lift a + p.lift (p.red x - a)))).mp (by
    rw [map_sub, map_add, p.section_eq,p.section_eq]
    abel)
  exact ⟨u,by rw [← hu]; abel⟩

variable (x : D) (y : ℕ → F)

def tail : ℕ → D
  | 0 => x
  | j+1 => (p.div_step (tail j) (y j)).choose

def delta (j : ℕ) : F := p.red (p.tail x y j) - y j
def term (j : ℕ) (a : F) : D := p.pi^j * p.lift a
def part (j : ℕ) : D := p.term j (y j) + p.term j (p.delta x y j)

theorem decomposition (j : ℕ) :
    x = ∑ i ∈ Finset.range j, p.part x y i + p.pi^j * p.tail x y j := by
  induction j with
  | zero => simp [tail]
  | succ j ih =>
    have he : p.tail x y j =
        p.lift (y j) + p.lift (p.delta x y j) + p.pi * p.tail x y (j+1) :=
      (p.div_step _ _).choose_spec
    rw [he] at ih
    rw [Finset.sum_range_succ]
    refine ih.trans ?_
    rw [part,term,term]
    ring

theorem full : x = ∑ i ∈ Finset.range N, p.part x y i := by
  simpa [p.zero] using p.decomposition x y N

def residual (j : ℕ) : D := p.front j x - p.embed (y j)

theorem delta_eq {j : ℕ} (hj : j < N) :
    p.embed (p.delta x y j) =
      p.residual x y j - ∑ i ∈ Finset.range j, p.front j (p.part x y i) := by
  have e := congrArg (p.front j) (p.decomposition x y j)
  rw [map_add,map_sum,p.front_top hj] at e
  rw [delta,map_sub,residual,e]
  abel

/-- No correction through j means precisely the input digits up to j. -/
theorem exact_word (h : ∀ j < N, p.delta x y j = 0) {j : ℕ} (hj : j < N) :
    p.residual x y j = ∑ i ∈ Finset.range j, p.front j (p.part x y i) := by
  apply sub_eq_zero.mp
  rw [← p.delta_eq x y hj,h j hj,map_zero]

#print axioms full
#print axioms delta_eq
end Digit
end ErdosWoods.Comparison.Orders.Tree
