import Three.BeneluxSizeWitness

/-!
# A single arithmetic inequality sufficient for three positions

The first test works with the full gcds and a factor of 18/17.
There are no auxiliary orders in the resulting sufficient condition.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

theorem first_condition {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    17*(b-a)^2 ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 *
        (a^2).gcd b * ((a+1)^2).gcd (b+1) ↔
    17*first a b ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 := by
  have pos := Nat.mul_pos (Nat.gcd_pos_of_pos_left b (pow_pos ha 2))
    (Nat.gcd_pos_of_pos_left (b+1) (pow_pos (by omega : 0 < a+1) 2))
  conv_rhs => rw [←Nat.mul_le_mul_left_iff pos]
  rw [←first_mul lt,mul_left_comm 17]
  rw [mul_assoc (18 * _),mul_comm (18 * _)]

theorem first_sufficient
    (test : ∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      17*(b-a)^2 ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 *
        (a^2).gcd b * ((a+1)^2).gcd (b+1)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
    (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩))
  have h := pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases first_obstruction hx lt same with l|r
  · have v := (first_condition hx lt).mp (test x y h lt six a b)
    exact l.not_ge (v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left _ _) 2)))
  have v := (first_condition (a:=x+1) (b:=y+1) (by omega) (by omega)).mp
    (test (x+1) (y+1) (by omega) (by omega) (by simpa using six) b c)
  exact r.not_ge (v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right _ _) 2)))

#print axioms first_sufficient
end ErdosWoods.Three.Benelux.Shared
