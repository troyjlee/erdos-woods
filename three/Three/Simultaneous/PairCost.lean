import Three.Simultaneous.Ready

/-! # Ordinary degree estimates before the three orders are counted -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open ErdosWoods.Three.Witt
variable {E : Tests R} {D : R} {m : ℕ}

theorem cross_bound {L : Size R} (hx : L.le d x) (hy : L.le d y) :
    L.le (p*d) (cross p x y) := by
  apply L.sum
  intro i hi
  have h := L.mul (L.mul (L.pow hy i) (L.pow hx (p-i))) (L.nat (p.choose i / p))
  rwa [Nat.add_zero,← Nat.add_mul,Nat.add_sub_of_le (mem_Ico.mp hi).2.le] at h

variable {L : Size R} [Fact p.Prime] {A B s Y : WittVector p R}

structure PairCost (L : Size R) (d : ℕ) (A : WittVector p R) : Prop where
  low : L.le d (lo A)
  high : L.le (p*d) (hi A)

namespace PairCost

theorem mono (h : PairCost L a A) (le : a ≤ b) : PairCost L b A :=
  ⟨L.mono h.low le,L.mono h.high (Nat.mul_le_mul_left _ le)⟩

theorem add (ha : PairCost L d A) (hb : PairCost L d B) : PairCost L d (A+B) := by
  constructor
  · rw [map_add];exact L.add ha.low hb.low
  rw [hi_add]
  exact L.sub (L.add ha.high hb.high) (cross_bound ha.low hb.low)

theorem sub (ha : PairCost L d A) (hb : PairCost L d B) : PairCost L d (A-B) := by
  have low : L.le d (lo (A-B)) := by rw [map_sub];exact L.sub ha.low hb.low
  refine ⟨low,?_⟩
  have e := hi_add (A-B) B
  rw [sub_add_cancel] at e
  have eq : hi (A-B) = hi A + cross p (lo (A-B)) (lo B) - hi B := by rw [e];ring
  rw [eq]
  exact L.sub (L.add ha.high (cross_bound low hb.low)) hb.high

theorem one (L : Size R) : PairCost L 0 (1 : WittVector p R) := by
  constructor
  · rw [map_one];exact L.one
  rw [hi_one];exact L.zero_at _

variable [CharP R p]

theorem mul (ha : PairCost L a A) (hb : PairCost L b B) : PairCost L (a+b) (A*B) := by
  constructor
  · rw [map_mul];exact L.mul ha.low hb.low
  rw [hi_mul,Nat.mul_add]
  refine L.add (L.mul (L.pow ha.low _) hb.high) ?_
  rw [Nat.add_comm];exact L.mul (L.pow hb.low _) ha.high

theorem pow (ha : PairCost L a A) (n : ℕ) : PairCost L (n*a) (A^n) := by
  induction n with
  | zero => rw [pow_zero,zero_mul];exact one _
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul ha

theorem prod {ι : Type*} {s : Finset ι} {f : ι → WittVector p R} {b : ι → ℕ}
    (t : ∀ i ∈ s, PairCost L (b i) (f i)) : PairCost L (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact one _
  | @insert i s u ih =>
    rw [sum_insert u,prod_insert u]
    exact (t _ (mem_insert_self ..)).mul (ih fun j m => t j (mem_insert_of_mem m))

theorem norm_cost (hs : PairCost L 1 s) (hy : PairCost L 1 Y) :
    PairCost L 111 (norm s Y) := ((hy.pow 3).mono (by decide)).sub (hy.mul (hs.pow 110))

theorem gap {Q r : WittVector p R}
    (hs : PairCost L 1 s) (hy : PairCost L 1 Y) (hq : PairCost L 35 Q)
    (hr : PairCost L 1 r) : PairCost L 111 (norm s Y-Q-r) :=
  ((norm_cost hs hy).sub (hq.mono (by decide))).sub (hr.mono (by decide))

end PairCost
#print axioms PairCost.gap
end ErdosWoods.Three.Simultaneous
