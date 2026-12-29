import Benelux.Allowance
import Benelux.Main
import Benelux.Orders
import Three.BeneluxInitial
import Three.BeneluxPowers

/-! The remaining possibilities for the general Benelux inequality. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

/-- This condition is necessary for an exception, taking n = 152.
Both pairs of corresponding entries must be multiplicatively independent. -/
theorem remaining {n : ℕ} (hn : 152 ≤ n) {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) < fresh a b) :
    let r := min (oddRad b) (oddRad (b+1))
    let q := max (oddRad b) (oddRad (b+1))
    1000000000 < b ∧ b^31 < (2*2^(2^(2^n : ℕ) : ℕ))^37 ∧
    2*r^3 < b ∧ 2*r*(r+2)*q ≤ b-a ∧
    (∀ i < 2, 1 < (a+i).primeFactors.card ∧
      ∀ m k : ℕ, m ≠ 0 ∨ k ≠ 0 → (a+i)^m ≠ (b+i)^k) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^3 ∧ ¬ b+1 ∣ (a+1)^4) := by
  obtain ⟨size, gap⟩ := search_bound ha lt left right bad
  refine ⟨lt_of_not_ge (fun low => bad.not_ge (initial_bound ha lt left right low)),
    exception_bound hn ha lt left right bad, size, gap, ?_, ?_⟩
  · intro i hi
    exact ⟨lt_of_not_ge fun small => bad.not_ge (single_prime_bound ha lt left right hi small),
      fun _ _ ex eq => bad.not_ge (dependent_bound ha lt left right hi ex eq)⟩
  · intro d e
    apply not_or.mp
    intro cap
    have sq := (Divisible.power_cap ha lt left right d e cap).1
    exact bad.not_ge (dependent_bound ha lt left right (i:=1) (m:=2) (n:=1)
      (by decide) (by decide) (by rw [pow_one, sq]))

#print axioms remaining
end ErdosWoods.Three.Benelux
