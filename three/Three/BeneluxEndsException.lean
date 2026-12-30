import Three.BeneluxSignFour

/-! # The exceptional center in the two eleventh-power residue tests -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem center_ne_1023 {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : x+1≠1023 := by
  intro eq
  have h := dividing_four (by omega) lt same (div 0 (by decide)) (div 2 (by decide))
  rw [show x=1022 by omega] at h
  exact (by decide +kernel : ¬ 4≤(1022*(1022+2)).primeFactors.card) h

#print axioms center_ne_1023
end ErdosWoods.Three.Benelux.Shared
