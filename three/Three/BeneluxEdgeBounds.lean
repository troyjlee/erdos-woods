import Three.BeneluxEdgeNineteen

/-!
# Two exterior bounds for dividing pairs

At either anchor z, write f for the outside entry two units away.
The comparison holds if D < 19f and 8 does not divide z. It also
holds if 6D < 31f and 16 does not divide z. No bound on the starts
or on the growth of individual prime exponents is imposed.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

def EdgeRange (z f D : ℕ) : Prop :=
  (¬8 ∣ z ∧ D < 19*f) ∨ (¬16 ∣ z ∧ 6*D < 31*f)

private theorem EdgeRange.close {x y z f D H L t E : ℕ} (budget : EdgeRange z f D)
    (hx : 0 < x) (div : x ∣ y) (ht : H*t=f) (he : H*E=D) (odd : Odd x)
    (c : Centre x y L t E) (jump : Jump x y (spread t E))
    (gap : (t=2 ∨ (t=6 ∧ 8 ∣ z)) ∧ f+25*H ≤ D) : False := by
  unfold EdgeRange at budget
  have pos : 0 < H := by
    by_contra! n
    rw [show H=0 by omega,zero_mul] at ht
    omega
  rcases gap with ⟨h,k⟩
  rcases h with t2 | ⟨t6,d⟩
  · subst t
    have low : 27 ≤ E := by
      apply Nat.le_of_mul_le_mul_left _ pos
      omega
    have bound := Nat.mul_le_mul_left H (c.thirty_eight hx div jump odd low)
    omega
  · subst t
    omega

theorem upper_comparison {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1)
    (budget : EdgeRange a (a+2) (gap a b)) :
    oddGcd (a+2) (b+2) ≤ oddGcd a b := by
  by_contra! fail
  have bad : oddGcd a b < upperG a b := fail
  by_cases even : 2 ∣ a
  · have small : ¬16 ∣ a := by unfold EdgeRange at budget; omega
    have u := upper_even_gap ha lt left right l r even small bad
    have c := upper_centre lt
    have j := upper_jump (by omega) lt left right l (by have := u.2;omega)
    rw [base_of_divides l r (by omega),one_mul] at c j
    exact budget.close (by omega) r (part_mul _ _) (upper_factor _ _)
      (by rw [Nat.odd_iff]; omega) c j u
  · have := odd_nineteen ha lt left right l r (by rw [Nat.odd_iff];omega) bad
    unfold EdgeRange at budget
    omega

theorem lower_comparison {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1)
    (budget : EdgeRange (a+1) (a-1) (gap a b)) :
    oddGcd (a-1) (b-1) ≤ oddGcd (a+1) (b+1) := by
  by_contra! fail
  have bad : oddGcd (a+1) (b+1) < lowerG a b := fail
  have small : ¬16 ∣ a+1 := by unfold EdgeRange at budget; omega
  have u := lower_even_gap ha lt left right l r small bad
  have c := lower_centre ha lt
  have ht : lowerG a b * lowerLow a b = a-1 := part_mul _ _
  have odd : Odd a := by
    rw [Nat.odd_iff]
    rcases u.1 with e|⟨e,_⟩ <;> rw [e] at ht <;> omega
  have big : 1 < gap a b := by have := u.2; omega
  have j := lower_jump ha lt left right r big
  rw [base_of_divides l r (by omega),one_mul] at c j
  exact budget.close (by omega) l ht (lower_factor ha lt) odd c j u

#print axioms upper_comparison
#print axioms lower_comparison
end ErdosWoods.Three.Benelux.Descent
