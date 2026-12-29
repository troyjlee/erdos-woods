import Three.BeneluxReducedExact

/-!
# One-column criteria for the fresh-prime bound

A quadratic multiplier at a single position suffices if it is small
relative to the opposite common factor and the two falling quotients.
There is no assumption about the powers in the other position.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

theorem left_budget {a b m : ℕ} (ha : 0 < a) (lt : a < b)
    (hm : 0 < m) (first : b ∣ m*a^2) (small : m ≤ (a+1).gcd (b+1)) :
    low a b + ((a+1).gcd (b+1) - m) * gap a b ≤ m * base a b := by
  have d := (powers ha lt m 1).1.mp first
  rw [pow_one] at d
  have le := Nat.le_of_dvd (Nat.mul_pos hm (Nat.add_pos_right _ (gap_pos lt))) d
  rw [(steps lt).1, mul_add m] at le
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (gap a b) small
  omega

theorem right_budget {a b n : ℕ} (ha : 0 < a) (lt : a < b)
    (hn : 0 < n) (second : b+1 ∣ n*(a+1)^2) (small : n ≤ a.gcd b)
    (sep : 0 < distance a b) :
    low (a+1) (b+1) + (a.gcd b+n) * gap a b ≤ n * base a b := by
  have d := (powers ha lt n 1).2.1.mp second
  rw [pow_one] at d
  have le := Nat.le_of_dvd (Nat.mul_pos hn sep) d
  rw [(steps lt).2] at le
  have hp : 0 < low (a+1) (b+1) := low_pos (by omega)
  have ord : gap a b ≤ base a b := by
    by_contra! bad
    have aux := Nat.mul_le_mul small (show distance a b ≤ gap a b by unfold distance; omega)
    omega
  unfold distance at le
  rw [Nat.sub_eq_zero_of_le ord,add_zero,Nat.mul_sub] at le
  rw [add_mul]
  omega

/-- Only the first position needs a quadratic multiplier. -/
theorem left_fresh {a b m L : ℕ} (ha : 0 < a) (lt : a < b)
    (hm : 0 < m) (first : b ∣ m*a^2) (small : m < (a+1).gcd (b+1))
    (price : m * base a b ≤ low a b + ((a+1).gcd (b+1)-m) * L) :
    fresh a b ≤ L := by
  exact (fresh_le_gap lt).trans (Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_left ((left_budget ha lt hm first small.le).trans price))
    (Nat.sub_pos_of_lt small))

/-- Only the second position needs a quadratic multiplier.
At zero distance the reduced gap is already one. -/
theorem right_fresh {a b n L : ℕ} (ha : 0 < a) (lt : a < b) (hl : 0 < L)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (hn : 0 < n) (second : b+1 ∣ n*(a+1)^2) (small : n ≤ a.gcd b)
    (price : n * base a b ≤ low (a+1) (b+1) + (a.gcd b+n) * L) :
    fresh a b ≤ L := by
  apply (fresh_le_gap lt).trans
  change gap a b ≤ L
  rcases square_or_separated ha lt right with fam|sep
  · omega
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_left ((right_budget ha lt hn second small (by omega)).trans price))
    (Nat.add_pos_right _ hn)

#print axioms left_fresh
#print axioms right_fresh
end ErdosWoods.Three.Benelux.Reduced
