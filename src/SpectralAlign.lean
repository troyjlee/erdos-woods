import SpectralDecrement

/-!
# Which comparisons pay a cross term in a scalar sink

Interacting core slots move in the same direction in phase one
and all follow the new target in phase two. Thus only a core slot
paired with an exterior slot can contribute a positive loss.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] {K d : ℕ}

namespace Trail
variable (T : Trail X ι K d) {x y : X} (j : ℕ) (i : ι)

def Aligned (x y : X) : Prop :=
  ∀ i, (T.ask x i = T.high x i ∧ T.ask y i = T.high y i) ∨
    (T.ask x i = T.low x i ∧ T.ask y i = T.low y i)

def miss (x y : X) (i : ι) := T.decrement j x i * (T.packet j y i - T.held j y i)

theorem follows (hx : x ∈ T.core) (h : T.ext j x i ≤ T.ask x i) :
    T.packet j x i ≤ T.held j x i := by
  have hd : T.ext (j+1) x i ≤ T.ext j x i := by
    obtain ⟨hb,_,_,hh⟩ := T.ordered x hx i
    rw [T.agrees _ _ hx,T.agrees _ _ hx]
    exact (change hb hh).1
  rw [T.inside hx, min_eq_right h]
  exact Nat.add_le_add_left hd _

theorem aligns (hx : x ∈ T.core) (hy : y ∈ T.core) (ha : T.Aligned x y) :
    T.miss j x y i = 0 := by
  obtain ⟨hb,hl,hu,hh⟩ := T.ordered y hy i
  unfold miss
  rcases lt_or_ge j K with hj|hj
  · rcases ha i with h|h
    · apply mul_eq_zero.mpr
      right
      apply Nat.sub_eq_zero_of_le (T.follows j i hy _)
      rw [T.agrees _ _ hy,h.2]
      exact (limits (hl.trans hu) hb).2
    · have he : T.ask x i ≤ T.ext (j+1) x i := by
        rw [T.agrees _ _ hx,path,ite_eq_left (Nat.succ_le_of_lt hj),h.1]
        exact le_max_left _ _
      have hle : T.held j x i ≤ T.packet j x i := by
        rw [T.inside hx,packet,model]
        omega
      rw [decrement,held_succ,min_eq_left hle,Nat.sub_self,zero_mul]
  · apply mul_eq_zero.mpr
    right
    apply Nat.sub_eq_zero_of_le (T.follows j i hy _)
    rw [T.agrees _ _ hy,lower_phase hj hb hh]
    exact (range_bound hb).2.trans hl

theorem miss_bound {U W : ℕ} (h : ∀ x ∈ T.core, ∀ i, T.high x i ≤ U)
    (hy : y ∉ T.core) (he : ∀ j, j ≤ 2*K → T.ext j y i ≤ W) :
    (∑ k ∈ range (2*K), T.miss k x y i) ≤ U * W := by
  calc
    _ ≤ ∑ k ∈ range (2*K), T.decrement k x i * W := by
      refine sum_le_sum fun k hk => Nat.mul_le_mul_left _ ?_
      rw [T.outside hy,packet,model,model]
      have := he (k+1) (Nat.succ_le_of_lt (mem_range.mp hk))
      omega
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (T.total_bounded i h)

#print axioms aligns
#print axioms miss_bound
end Trail
end ErdosWoods.Comparison.Orders.Filtration
