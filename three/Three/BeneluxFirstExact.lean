import Three.BeneluxFirstForms

/-!
# Exact value of the first size test

At (1,0) clearing the column gcds leaves the reduced gap squared
times the two unused factors. This also gives a criterion using
only the original entries and their common divisors.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

/-- The common absolute value of the two first forms. -/
def first (a b : ℕ) := (upper_form a b 1 0).natAbs

theorem first_lower (a b : ℕ) : (lower_form a b 1 0).natAbs = first a b := by
  rw [(first_forms a b).1,Int.natAbs_neg];rfl

theorem first_mul {a b : ℕ} (lt : a < b) :
    (a^2).gcd b * ((a+1)^2).gcd (b+1) * first a b = (b-a)^2 := by
  have h := congrArg Int.natAbs (first_forms a b).2
  rw [←Int.ofNat_sub lt.le] at h
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,first] using h

theorem square_gcd (a b : ℕ) : (a^2).gcd b = a.gcd b * used a b := by
  have eq : (a^2).gcd b = ((a.gcd b)^2).gcd b := by
    rw [←Nat.pow_gcd_pow,Nat.gcd_assoc,
        Nat.gcd_eq_right (dvd_pow_self b (by decide : 2 ≠ 0))]
  rw [eq,pow_two,used,Nat.gcd_comm (high a b),←Nat.gcd_mul_left (a.gcd b) (a.gcd b) (high a b),high_mul]

theorem square_unused (a b : ℕ) :
    (a^2).gcd b * unused a b = (a.gcd b)^2 := by
  rw [square_gcd,mul_assoc,split,pow_two]

theorem first_exact {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    first a b = gap a b^2 * (unused a b * unused (a+1) (b+1)) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.gcd_pos_of_pos_left b (pow_pos ha 2))
    (Nat.gcd_pos_of_pos_left (b+1) (pow_pos (Nat.succ_pos a) 2)))
  rw [first_mul lt,mul_comm (gap a b^2),←mul_assoc,
    mul_mul_mul_comm ((a^2).gcd b),square_unused,square_unused,←mul_pow,←mul_pow,gap_mul]

theorem first_small_iff {a b L : ℕ} (ha : 0 < a) (lt : a < b) :
    first a b ≤ L^2 ↔ (b-a)^2 ≤ (a^2).gcd b * ((a+1)^2).gcd (b+1) * L^2 := by
  rw [←first_mul lt]
  exact (Nat.mul_le_mul_left_iff (Nat.mul_pos (Nat.gcd_pos_of_pos_left b (pow_pos ha 2))
    (Nat.gcd_pos_of_pos_left (b+1) (pow_pos (Nat.succ_pos a) 2)))).symm

#print axioms first_exact
#print axioms first_small_iff
end ErdosWoods.Three.Benelux.Reduced
