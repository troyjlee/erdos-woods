import Match.Ratio
import Match.FineHalf
import Three.BeneluxLocatorHalf

/-! # A uniform center ratio above 19/2 for all-dividing triples -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three
open Benelux
variable {x y : ℕ}

theorem match_center_19_2 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y+1)^2 ∣ (x+1)^19 := by
  intro c
  obtain ⟨s,V,B,lo,form,prod,fresh,cap,_,_,start,gap⟩ := center_data_gap lt same div
    (by decide : 0<2) (by decide : 17≤9*2) c
  exact Dividing.Tenth.Locator.half (by omega) lo form prod fresh cap
    (gap_half lt same div c gap) (gap_half_small lt same div c gap)
    (gap_half_descent lt same div c gap)

theorem match_ratio_19_2 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 19*(x+1).factorization p < 2*(y+1).factorization p := by
  exact ratio_of_exclusion same (match_center_19_2 lt same div)

theorem match_center_ten_fine (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10) : x+1<2^47 := by
  obtain ⟨s,_,_,_,_,_,_,_,_,_,_,gap⟩ := center_data_gap lt same div
    (by decide : 0<1) (by decide : 9≤9*1) (by simpa using cap)
  exact (gap_unital lt same div cap gap).1

#print axioms match_center_19_2
#print axioms match_ratio_19_2
#print axioms match_center_ten_fine
end ErdosWoods.Three
