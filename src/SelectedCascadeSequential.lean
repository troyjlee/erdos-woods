import SelectedCascadeProgram
/-! Progressive propagation stabilizes after the number of positions in the array. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

variable {B : Board D} {R : Type} [CommRing R]

namespace Kit

variable {k : Kit D N R} {v x y z w : Point D N → R} {δ : R}

omit [Fintype D] in
theorem in_time {i : Point D N} {e : Hop D N} (h : k.mask B v (B.age i) e ≠ 0)
    (hk : k.Ordered B) {j} (hl : k.low (dst e) j ≠ 0) : B.age j < B.age i := by
  have he : B.age (src e) = B.age i := by
    by_contra hne
    simp [mask,hne] at h
  rw [← he,B.des,← hk.low _ _ hl]
  linarith

theorem reflect_agree (hk : k.Ordered B) {i : Point D N}
    (hw : ∀ j, B.age j < B.age i → z j = w j) :
    k.reflect B v x y z (B.age i) = k.reflect B v x y w (B.age i) := by
  have hf : k.feed B v x y z (B.age i) = k.feed B v x y w (B.age i) := by
    funext e
    unfold feed
    congr 1
    refine sum_congr rfl fun h _ => ?_
    by_cases ht : k.mask B v (B.age i) h = 0
    · simp [ht]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hl : k.low (dst h) j = 0
    · simp [hl]
    rw [hw j (in_time ht hk hl)]
  funext j
  simp only [reflect,hf]

theorem agree (hk : k.Ordered B) {i : Point D N}
    (hw : ∀ j, B.age j < B.age i → z j = w j) :
    k.advance B v δ x y z i = k.advance B v δ x y w i := by
  unfold advance
  rw [reflect_agree (v:=v) (x:=x) (y:=y) hk hw]
  congr 2
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = src e ∧ j = dst e
  · rw [hw j (by rw [h.1,B.des,h.2]; linarith)]
  by_cases ht : k.mask B v (B.age i) e = 0
  · simp [line,h,ht]
  by_cases hl : k.low (dst e) j = 0
  · simp [line,h,hl]
  rw [hw j (in_time ht hk hl)]

def stages (B : Board D) (i : Point D N) := univ.filter (fun j : Point D N => B.age j < B.age i)

omit [CommRing R] in
theorem stabilize {u : Point D N → R} {f : (Point D N → R) → Point D N → R}
    (hf : ∀ i z w, (∀ j, B.age j < B.age i → z j = w j) → f z i = f w i)
    (n : ℕ) (i) (hn : (stages B i).card < n) :
    (f^[n] z) i = (f^[n] u) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply hf
    intro j hj
    have h : stages B j ⊂ stages B i := by
      constructor
      · exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hj⟩
      intro h
      exact (lt_irrefl _) (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hj⟩))).2
    exact ih j ((card_lt_card h).trans_le (Nat.le_of_lt_succ hn))

theorem run_indep (hk : k.Ordered B) (u : Point D N → R) :
    k.signal B v δ x y =
      (k.advance B v δ x y)^[Fintype.card (Point D N)] u := by
  funext i
  refine stabilize (B:=B) (fun _ _ _ => agree hk) _ i ?_
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _, fun h => ?_⟩
  exact (lt_irrefl _) (mem_filter.mp (h (mem_univ i))).2

theorem fixed (hk : k.Ordered B) :
    k.signal B v δ x y = k.advance B v δ x y (k.signal B v δ x y) := by
  conv_lhs => rw [run_indep hk (k.advance B v δ x y 0)]
  exact Function.iterate_succ_apply' _ _ _

theorem fixed_unique (hk : k.Ordered B) (h : z = k.advance B v δ x y z) :
    k.signal B v δ x y = z := by
  rw [run_indep hk z]
  exact Function.iterate_fixed h.symm _

#print axioms fixed
end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
