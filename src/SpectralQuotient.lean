import SpectralExchange

/-!
# Increasing orders by a common quotient

Fix a class of slots with the same chosen basis B. There the new
orders are higher in each coordinate. Elsewhere every auxiliary order
is below all the main orders, so the quotient preserves those flags.
The common coordinate map sends (v,w) to (v+wB,w). The second block
comes first in the filtration.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Exchange
open Finset Matrix Sum
open scoped Classical
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {X : Type} {q f : ι → ℕ}

variable (A : Scene E X ι) (w : X → ι → ℕ) (S : Set X)
  (B : Matrix ι ι E)

def result : Scene E X (ι ⊕ ι) where
  order x := if x ∈ S then Sum.elim (w x) (A.order x) else Sum.elim (A.order x) (w x)
  rows x := fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E)

def lower : ι ⊕ ι → ι ⊕ ι → Prop
  | inl _, inr _ => True
  | _, _ => False

def upper : ι ⊕ ι → ι ⊕ ι → Prop
  | inr _, inl _ => True
  | _, _ => False

def quotient (R : X → Matrix ι ι E) (hR : ∀ x, R x * A.rows x = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, A.order x ≤ w x)
    (outside : ∀ x ∉ S, ∀ i k, w x i ≤ A.order x k) :
    {F : Move (A.pair (packets E w)) (result A w S) lower //
      F.L = fromBlocks 1 0 B 1 ∧ ∀ x, (F.T x).UnitVolume} := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) E := fromBlocks (1 : Matrix ι ι E) 0 B 1
  have choice (x : X) :
      ∃ T : Adapted E (Sum.elim (A.order x) (w x)) ((result A w S).order x),
        T.UnitVolume ∧ ∀ i j, ¬ lower i j →
        (T.M * fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j = (result A w S).rows x i j := by
    simp only [result]
    by_cases h : x ∈ S
    · rw [ite_eq_left h]
      refine ⟨swapUp E (inside x h), swapUp_unit E _, ?_⟩
      change ∀ i j, ¬ lower i j → (fromBlocks 0 (1 : Matrix ι ι E) (-1 : Matrix ι ι E) 1 *
        fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j = _
      rw [same x h]
      simp only [L,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,
        Matrix.mul_one,add_zero,zero_add,Matrix.neg_mul,neg_add_cancel]
      rintro (i|i) (j|j) h <;> first | rfl | exact False.elim (h trivial)
    · rw [ite_eq_right h]
      refine ⟨stayUp (-(B * R x)) (outside x h),stayUp_unit _ _,?_⟩
      change ∀ i j, ¬ lower i j →
        (fromBlocks (1 : Matrix ι ι E) 0 (-(B * R x)) (1 : Matrix ι ι E) *
        fromBlocks (A.rows x) 0 0 (1 : Matrix ι ι E) * L) i j = _
      simp [L,fromBlocks_multiply,Matrix.mul_assoc,hR]
  choose T ht ht' using choice
  exact ⟨⟨L,T,fun x => (ht x).regular,ht'⟩,rfl,ht⟩

#print axioms quotient
end ErdosWoods.Comparison.Orders.Filtration.Exchange
