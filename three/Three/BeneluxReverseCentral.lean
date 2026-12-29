import Three.BeneluxReverse
import Three.BeneluxReverseCenter

/-! The central cubic exclusion with the small-start condition removed. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

/-- Two reverse squares at the endpoints force a valuation ratio
strictly larger than three in the middle. -/
theorem central {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬ y+1 ∣ (x+1)^3 := by
  by_cases large : 512 ≤ x
  · exact Center.cube_large large lt s₀ s₁ s₂ r₀ r₂
  have high := beyond_initial hx lt s₀ s₁ s₂
  intro cap
  have bound := (Nat.le_of_dvd (Nat.pow_pos (Nat.succ_pos x)) cap).trans
    (Nat.pow_le_pow_left (show x+1 ≤ 512 by omega) 3)
  omega

#print axioms central
end ErdosWoods.Three.Benelux.Reverse
