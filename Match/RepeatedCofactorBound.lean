import Match.RepeatedCofactorCheck
import Match.RepeatedCofactorReduce

/-! # A simple cofactor for large two-prime centres -/
set_option autoImplicit false
namespace ErdosWoods.Three

variable {x y p e q m : ℕ}

theorem selected_cofactor_one_200 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^200≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p) : m=1 := by
  by_contra ne
  obtain ⟨hi,cut⟩ := RepeatedCofactor.reduce lt same div high hp hq ep shape sel ne
  exact cut (RepeatedCofactor.checked hp hi)

theorem match_two_one_200 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^200≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (orient : p^e≤q^m) : m=1 :=
  selected_cofactor_one_200 lt same div high hp hq ep shape
    (PowerSpacing.forced lt same div (by omega) hp hq shape orient)

#print axioms match_two_one_200
end ErdosWoods.Three
