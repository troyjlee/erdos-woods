import OrdersBinary

/-!
# Equal refinement of both parts of a dyadic splitting tree
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical


def grow : Shape → ℕ → Shape
  | .leaf, l => complete l
  | .fork u v, l => .fork (grow u l) (grow v l)

def growLeaves : (s : Shape) → (l : ℕ) → (grow s l).Leaf ≃ s.Leaf × Fin (2^l)
  | .leaf, l => (completeLeaves l).trans (Equiv.punitProd _).symm
  | .fork u v, l => (Equiv.sumCongr (growLeaves u l) (growLeaves v l)).trans
      (Equiv.sumProdDistrib _ _ _).symm

theorem grow_depth (s : Shape) (l : ℕ) (i : (grow s l).Leaf) :
    (grow s l).depth i = s.depth (growLeaves s l i).1 + l := by
  induction s with
  | leaf => exact (complete_depth l i).trans (Nat.zero_add l).symm
  | fork u v hu hv =>
    rcases (show (grow u l).Leaf ⊕ (grow v l).Leaf from i) with i|i
    · exact (congrArg Nat.succ (hu i)).trans (Nat.succ_add _ _).symm
    · exact (congrArg Nat.succ (hv i)).trans (Nat.succ_add _ _).symm

abbrev Canopy (k a l : ℕ) := grow (bloom k a) l

def encode (k a l : ℕ) :
    (Canopy k a l).Leaf ≃ Fin ((2^k-1)*2^l) ⊕ Fin (2^a * 2^l) :=
  (growLeaves _ l).trans ((Equiv.prodCongr (bloomLeaves k a) (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)))


theorem canopy_depth (k a l : ℕ) (i : (Canopy k a l).Leaf) :
    (Canopy k a l).depth i =
      Sum.elim (fun _ => k+l) (fun _ => k+a+l) (encode k a l i) := by
  rw [grow_depth,bloom_depth,encode]
  cases e : growLeaves (bloom k a) l i with
  | mk b j =>
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply,labelDepth,e,Prod.map_apply]
    cases bloomLeaves k a b <;> rfl

theorem inverse_share (s : Shape) (i : s.Leaf) (v : ℝ) :
    v / s.share i = v * 2^(s.depth i) := by
  simp [share,div_eq_mul_inv,inv_pow]

variable {X : Type}

def splitLeaf (k a l : ℕ) (u : X → ℕ) (v : Fin (2^a * 2^l) → X → ℕ)
    (i : (Canopy k a l).Leaf) : X → ℕ :=
  Sum.elim (fun _ => u) v (encode k a l i)

theorem splitLeaf_sum (k a l : ℕ) (u : X → ℕ) (v : Fin (2^a * 2^l) → X → ℕ)
    (x : X) :
    ∑ i, splitLeaf k a l u v i x = ((2^k-1)*2^l) * u x + ∑ i, v i x := by
  rw [← (encode k a l).symm.sum_comp,Fintype.sum_sum_type]
  simp [splitLeaf]

theorem splitLeaf_cost (k a l : ℕ) (u : X → ℕ) (v : Fin (2^a * 2^l) → X → ℕ)
    (W : (X → ℕ) → ℝ) {δ : ℝ} (h : ∀ i, W (v i) ≤ δ) :
    (∑ i, W (splitLeaf k a l u v i) / (Canopy k a l).share i) ≤
    ((((2^k-1)*2^l : ℕ):ℝ) * 2^(k+l) * W u + 2^k * (2^a * 2^l)^2 * δ) := by
  simp_rw [inverse_share,canopy_depth]
  rw [← (encode k a l).symm.sum_comp,Fintype.sum_sum_type]
  simp only [splitLeaf,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]
  apply add_le_add
  · rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    exact le_of_eq (by ring)
  · calc
      _ ≤ ∑ _ : Fin (2^a * 2^l), δ * 2^(k+a+l) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (by positivity)
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
        push_cast
        ring

#print axioms splitLeaf_cost
end ErdosWoods.Comparison.Orders.Null
