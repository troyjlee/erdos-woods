import Three.BeneluxEdgeApply
import Three.BeneluxEdgeSeventh

/-! # Both endpoints require a valuation ratio greater than seven -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem endpoint_seven {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬ y∣x^7 ∧ ¬ y+2∣(x+2)^7 :=
  endpoint_seven_of_classification Dividing.Edge.seventh lt same div

theorem dividing_jumps_seven {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∀ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      7*(x+i).factorization p < (y+i).factorization p := by
  have l : x∣y := div 0 (by decide)
  have p : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have start := dividing_start p lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨a,b⟩ := endpoint_seven lt same div
  have c := Dividing.center_seven (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  intro i hi
  apply high_factor (by omega) (by omega) (same i hi)
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact a
  · exact c
  · exact b

#print axioms endpoint_seven
#print axioms dividing_jumps_seven
end ErdosWoods.Three.Benelux.Shared
