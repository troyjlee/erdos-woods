import Three.BeneluxAllowanceFirst
import Three.BeneluxFourth

/-! # Conditions on the pairs still needed in the relaxed size test -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

private theorem easy {D x y X Y : ℕ} (small : 3*D ≤ x.gcd y) :
    17*D^2 ≤ coefficient y * (x.gcd y)^2 * allowance X Y := by
  have price : 3 ≤ coefficient y := by unfold coefficient;split_ifs <;> decide
  calc
    _ ≤ 3*(3*D)^2 := by nlinarith
    _ ≤ coefficient y * (x.gcd y)^2 := Nat.mul_le_mul price (Nat.pow_le_pow_left small _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by unfold allowance; positivity)

theorem allowance_failure {a b : ℕ} (ha : 1 < a) (lt : a < b) (six : 6 ∣ b-a)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
      (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b) < 17 * gap a b ^ 2) :
    min (a.gcd b) ((a+1).gcd (b+1)) < 3*gap a b ∧
    (∀ i < 2, ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → (a+i)^m ≠ (b+i)^n) ∧
    ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) := by
  have ap : 0 < a := by omega
  have big : min (a.gcd b) ((a+1).gcd (b+1)) < 3*gap a b := by
    by_contra! small
    exact bad.not_ge (le_min (easy (le_min_iff.mp small).1) (easy (le_min_iff.mp small).2))
  have fail (l : first a b ≤ (a.gcd b)^2)
      (r : first a b ≤ ((a+1).gcd (b+1))^2) : False := by
    apply bad.not_ge
    apply first_implies_allowance ha lt six left right
    apply (first_condition ap lt).mpr
    have t : first a b ≤ (min (a.gcd b) ((a+1).gcd (b+1)))^2 := by
      rcases le_total (a.gcd b) ((a+1).gcd (b+1)) with h|h
      · rwa [min_eq_left h]
      rwa [min_eq_right h]
    exact Nat.mul_le_mul (by decide) t
  have ind : ∀ i < 2, ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → (a+i)^m ≠ (b+i)^n := by
    intro i hi m n nz eq
    obtain ⟨l,r⟩ := dependent_size ap lt left right hi nz eq
    rw [first_lower] at r
    exact fail (l.trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))
      (r.trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))
  refine ⟨big,ind,?_,?_⟩
  · rintro ⟨l,r⟩
    obtain ⟨u,v⟩ := size_weighted (i:=1) (j:=1) (n:=3) ap lt (by decide)
      (by decide) (by decide) (by simpa using l) (by simpa using r)
    exact fail (u (by decide)).le (v (by decide)).le
  intro l r
  apply not_or.mp
  intro caps
  have sq := (Divisible.fourth_cap ap lt left right l r caps).1
  exact ind 1 (by decide) 2 1 (by decide) (by rw [pow_one,sq])

#print axioms allowance_failure
end ErdosWoods.Three.Benelux.Shared
