import Match.Fraction
import Three.BeneluxQuarticCandidate
import Three.BeneluxQuarticNineScan

/-! # Excluding a common ratio cap of 82/9 at the center -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three
open Benelux Benelux.Shared
variable {x y : ℕ}

theorem match_center_82_9 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y+1)^9 ∣ (x+1)^82 := by
  intro c
  obtain ⟨s,V,B,lo,form,prod,fresh,cap,ub,lim⟩ := center_data lt same div
    (by decide : 0<9) (by decide : 73≤9*9) c
  obtain ⟨n,C,R,Z,low,hi,cp,co,eq,rem,sq⟩ :=
    Dividing.Tenth.quartic_candidate (by omega) lo form prod fresh cap ub lim
  exact Dividing.Tenth.quartic_nine_scan low hi cp co eq rem sq

theorem match_ratio_82_9 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 82*(x+1).factorization p < 9*(y+1).factorization p := by
  exact ratio_of_exclusion same (match_center_82_9 lt same div)

#print axioms match_center_82_9
#print axioms match_ratio_82_9
end ErdosWoods.Three
