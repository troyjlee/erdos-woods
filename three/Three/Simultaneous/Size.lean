import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Upper bounds on degree and lower bounds on order

The argument applies to any multiplicative filtrations. All degrees and
orders are integral, with the ordinary paper units multiplied by p.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

/-- Upper bounds on degree, allowing zero at every level. -/
structure Size (R : Type*) [CommRing R] where
  le : ℕ → R → Prop
  zero : le 0 0
  one : le 0 1
  neg : ∀ {a x}, le a x → le a (-x)
  add : ∀ {a x y}, le a x → le a y → le a (x+y)
  mul : ∀ {a b x y}, le a x → le b y → le (a+b) (x*y)
  mono : ∀ {a b x}, le a x → a ≤ b → le b x

namespace Size
variable (D : Size R)

theorem zero_at (n : ℕ) : D.le n 0 := D.mono D.zero (Nat.zero_le _)

theorem nat (n : ℕ) : D.le 0 (n:R) := by
  induction n with
  | zero => rw [Nat.cast_zero];exact D.zero
  | succ n ih => rw [Nat.cast_succ];exact D.add ih D.one

theorem sub (hx : D.le a x) (hy : D.le a y) : D.le a (x-y) := by
  rw [sub_eq_add_neg]
  exact D.add hx (D.neg hy)

theorem pow (hx : D.le a x) (n : ℕ) : D.le (n*a) (x^n) := by
  induction n with
  | zero => rw [zero_mul,pow_zero];exact D.one
  | succ n ih => rw [Nat.succ_mul,pow_succ];exact D.mul ih hx

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (t : ∀ i ∈ s, D.le a (f i)) :
    D.le a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact D.zero_at _
  | @insert i s u ih =>
    rw [sum_insert u]
    exact D.add (t _ (mem_insert_self ..)) (ih fun j m => t j (mem_insert_of_mem m))

theorem prod {ι : Type*} {s : Finset ι} {f : ι → R} {b : ι → ℕ}
    (t : ∀ i ∈ s, D.le (b i) (f i)) : D.le (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty];exact D.one
  | @insert i s u ih =>
    rw [sum_insert u,prod_insert u]
    exact D.mul (t _ (mem_insert_self ..)) (ih fun j m => t j (mem_insert_of_mem m))

end Size

/-- Lower bounds on a vanishing order. -/
structure Order (R : Type*) [CommRing R] where
  ge : ℕ → R → Prop
  trivial : ∀ x, ge 0 x
  zero : ∀ n, ge n 0
  neg : ∀ {a x}, ge a x → ge a (-x)
  add : ∀ {a x y}, ge a x → ge a y → ge a (x+y)
  mul : ∀ {a b x y}, ge a x → ge b y → ge (a+b) (x*y)
  mono : ∀ {a b x}, ge a x → b ≤ a → ge b x

namespace Order
variable (O : Order R)

theorem sub (hx : O.ge a x) (hy : O.ge a y) : O.ge a (x-y) := by
  rw [sub_eq_add_neg]
  exact O.add hx (O.neg hy)

theorem pow (hx : O.ge a x) (n : ℕ) : O.ge (n*a) (x^n) := by
  induction n with
  | zero => rw [zero_mul];exact O.trivial _
  | succ n ih => rw [Nat.succ_mul,pow_succ];exact O.mul ih hx

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (t : ∀ i ∈ s, O.ge a (f i)) :
    O.ge a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact O.zero _
  | @insert i s u ih =>
    rw [sum_insert u]
    exact O.add (t _ (mem_insert_self ..)) (ih fun j m => t j (mem_insert_of_mem m))

end Order

end ErdosWoods.Three.Simultaneous
