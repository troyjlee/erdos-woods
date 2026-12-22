import SpectralQuotient

/-!
# Decreasing orders by a common graph

Here the first block is earlier. On the chosen slots the graph
takes the smaller orders, with the old orders passed to the quotient.
Elsewhere all auxiliary orders are high enough for the current flag
to remain unchanged. The coordinate map sends (v,w) to (v,w-vP).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Exchange
open Finset Matrix Sum
open scoped Classical
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {X : Type} {q f : ι → ℕ}

variable (A : Scene E X ι) (w : X → ι → ℕ) (S : Set X)
  (B : Matrix ι ι E)

def graph (P : Matrix ι ι E) (hP : B * P = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, w x ≤ A.order x)
    (outside : ∀ x ∉ S, ∀ i k, A.order x i ≤ w x k) :
    {F : Move (A.pair (packets E w)) (result A w S) upper //
      F.L = fromBlocks 1 (-P) 0 1 ∧ ∀ x, (F.T x).UnitVolume} := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) E := fromBlocks 1 (-P) 0 1
  have choice (x : X) :
      ∃ T : Adapted E (Sum.elim (A.order x) (w x)) ((result A w S).order x),
        T.UnitVolume ∧ ∀ i j, ¬ upper i j →
        (T.M * fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j =
          (result A w S).rows x i j := by
    simp only [result]
    by_cases h : x ∈ S
    · rw [ite_eq_left h]
      refine ⟨swapDown E (inside x h), swapDown_unit E _, ?_⟩
      change ∀ i j, ¬ upper i j →
        (fromBlocks (1 : Matrix ι ι E) (1 : Matrix ι ι E) (-1 : Matrix ι ι E) 0 *
        fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j = _
      rw [same x h]
      simp only [L,fromBlocks_multiply,Matrix.mul_zero,Matrix.one_mul,
        Matrix.mul_one,add_zero,zero_add,Matrix.neg_mul,Matrix.mul_neg,hP,neg_add_cancel,neg_neg]
      rintro (i|i) (j|j) h <;> first | rfl | exact False.elim (h trivial)
    · rw [ite_eq_right h]
      refine ⟨stayDown (A.rows x * P) (outside x h),stayDown_unit _ _,?_⟩
      change ∀ i j, ¬ upper i j →
        (fromBlocks (1 : Matrix ι ι E) (A.rows x * P) 0 (1 : Matrix ι ι E) *
        fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j = _
      simp [L,fromBlocks_multiply]
  choose T ht ht' using choice
  exact ⟨⟨L,T,fun x => (ht x).regular,ht'⟩,rfl,ht⟩

#print axioms graph
end ErdosWoods.Comparison.Orders.Filtration.Exchange
