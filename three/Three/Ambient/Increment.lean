import Three.Ambient.Translate

/-!
# Small Witt increments are closed under multiplication by arbitrary vectors

This gives the order of every polynomial relation on a translated graph,
including the upper coordinate of the cubic relation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Grouped (Slot)

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
variable {O : Order R} {x y : WittVector p R}

/-- The two integral thresholds for a length-two increment. -/
structure Small (O : Order R) (x : WittVector p R) : Prop where
  low : O.ge 1 (lo x)
  high : O.ge p (hi x)

namespace Small

theorem zero (O : Order R) : Small O (0 : WittVector p R) := by
  constructor
  · rw [map_zero];exact O.zero _
  rw [hi_zero];exact O.zero _

theorem add (a : Small O x) (b : Small O y) : Small O (x+y) := by
  constructor
  · rw [map_add];exact O.add a.low b.low
  rw [hi_add]
  refine O.sub (O.add a.high b.high) (O.sum fun i h => ?_)
  have u := O.mul (O.mul (O.pow b.low i) (O.pow a.low (p-i)))
    (O.trivial ((p.choose i / p:ℕ):R))
  rwa [add_zero,mul_one,mul_one,Nat.add_sub_of_le (Finset.mem_Ico.mp h).2.le] at u

variable [CharP R p]

theorem times (a : Small O x) (z : WittVector p R) : Small O (z*x) := by
  constructor
  · rw [map_mul]
    exact O.mono (O.mul (O.trivial _) a.low) (by omega)
  rw [hi_mul]
  exact O.add (O.mono (O.mul (O.trivial _) a.high) (by omega))
    (O.mono (O.mul (O.pow a.low p) (O.trivial _)) (by omega))

theorem sub (a : Small O x) (b : Small O y) : Small O (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add (b.times (-1))

end Small

/-- A Witt polynomial and its constant term agree up to a small increment. -/
def Close (O : Order R) (x y : WittVector p R) : Prop := Small O (x-y)

namespace Close

variable {u v : WittVector p R}

theorem refl (x : WittVector p R) : Close O x x := by rw [Close,sub_self];exact Small.zero _

variable [CharP R p]

theorem sub (a : Close O x u) (b : Close O y v) : Close O (x-y) (u-v) := by
  rw [Close,show x-y-(u-v) = (x-u)-(y-v) by ring]
  exact Small.sub a b

theorem mul (a : Close O x u) (b : Close O y v) : Close O (x*y) (u*v) := by
  rw [Close,show x*y-u*v = y*(x-u)+u*(y-v) by ring]
  exact (Small.times a y).add (Small.times b u)

theorem pow (a : Close O x u) (n : ℕ) : Close O (x^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact refl _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul a

theorem prod {ι : Type*} {s : Finset ι} {A B : ι → WittVector p R}
    (t : ∀ i ∈ s, Close O (A i) (B i)) :
    Close O (∏ i ∈ s, A i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty];exact refl _
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact (t _ (Finset.mem_insert_self ..)).mul (ih fun j hj => t j (Finset.mem_insert_of_mem hj))

end Close

#print axioms Close.prod
end ErdosWoods.Three.Ambient
