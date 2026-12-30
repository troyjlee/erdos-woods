import Three.BeneluxEndsReduction
import Three.BeneluxEndsChecked

/-! # One endpoint has a prime whose exponent increases by a factor greater than ten -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem no_endpoint_tenths {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y∣x^10 ∧ y+2∣(x+2)^10) :=
  no_tenths_of_checked Dividing.Ends.Ten.checked lt same div

theorem endpoint_jump_ten {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < (y+i).factorization p := by
  have pos : 0<x := by
    have l : x∣y := div 0 (by decide)
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  by_cases a : y∣x^10
  · have b := fun h => no_endpoint_tenths lt same div ⟨a,h⟩
    exact ⟨2,.inr rfl,high_factor (by omega) (by omega) (same 2 (by decide)) b⟩
  exact ⟨0,.inl rfl,high_factor pos (by omega) (same 0 (by decide)) a⟩

#print axioms no_endpoint_tenths
#print axioms endpoint_jump_ten
end ErdosWoods.Three.Benelux.Shared
