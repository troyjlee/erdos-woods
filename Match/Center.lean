import Match.Height
import Three.BeneluxMassHeight

/-! # The center of every all-dividing match exceeds the ninth power at some prime -/

set_option autoImplicit false
namespace ErdosWoods.Three
open Benelux.Shared

private theorem positive_start {x y : ℕ} (lt : x<y) (div : ∀ i<3, x+i∣y+i) : 0<x := by
  have l : x∣y := div 0 (by decide)
  by_contra! h
  rw [show x=0 by omega,zero_dvd_iff] at l
  omega

theorem match_no_center_nine {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬y+1∣(x+1)^9 :=
  no_center_nine_of_height (positive_start lt div) lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide)) (match_power same)

theorem match_center_jump {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p :=
  high_factor (by omega) (by omega) (same 1 (by decide)) (match_no_center_nine lt same div)

theorem match_center_jumps {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      (if 2^446≤x+1 then 11 else if 2^128≤x+1 then 10 else 9)*(x+1).factorization p
        < (y+1).factorization p := by
  apply high_factor (by omega) (by omega) (same 1 (by decide))
  split
  · exact fun cap => (match_center_eleven lt same div cap).not_ge (by assumption)
  split
  · exact fun cap => (match_center_ten lt same div cap).not_ge (by assumption)
  exact match_no_center_nine lt same div

#print axioms match_no_center_nine
#print axioms match_center_jump
#print axioms match_center_jumps
end ErdosWoods.Three
