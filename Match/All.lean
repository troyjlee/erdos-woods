import Match.TenDefect
import Match.MixedWitness
import Match.OrbitPacking
import Match.SharedUnique
import Match.StrictNear
import Match.RadicalNear
import Match.ThirteenJump
import Match.PrimeQuotient
import Match.TwoStructure
import Match.TwoDistance
import Match.ExcessNear
import Match.ConcentratedSupportTwo
import Match.ConcentrationSigned
import Match.ConcentratedSupportSplit
import Match.DividingRates
import Match.FineEleven
import Match.FineFourteen
import Match.FineFifteen
import Match.EndpointJumps
import Match.CappedRational

/-! # A single prime witnessing every applicable center bound -/

set_option autoImplicit false
set_option exponentiation.threshold 23000
namespace ErdosWoods.Three
open Benelux.Shared

theorem match_center_steps {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      10*(x+1).factorization p ≤ (y+1).factorization p ∧
      (2^47≤x+1 → 10*(x+1).factorization p < (y+1).factorization p) ∧
      (2^85≤x+1 → 11*(x+1).factorization p < (y+1).factorization p) ∧
      (2^606≤x+1 → 14*(x+1).factorization p < (y+1).factorization p) ∧
      (2^4398≤x+1 → 15*(x+1).factorization p < (y+1).factorization p) := by
  have step {n k : ℕ} (high : 2^k≤x+1) (cut : y+1∣(x+1)^n → x+1<2^k) :=
    high_factor (by omega : 0<x+1) (by omega : 0<y+1) (same 1 (by decide))
      (show ¬y+1∣(x+1)^n from fun c => (cut c).not_ge high)
  by_cases a15 : 2^4398≤x+1
  · obtain ⟨p,h,d,u⟩ := step a15 (match_center_fifteen_fine lt same div)
    exact ⟨p,h,d,by omega,by omega,by omega,by omega,by omega⟩
  by_cases a14 : 2^606≤x+1
  · obtain ⟨p,h,d,u⟩ := step a14 (match_center_fourteen_fine lt same div)
    exact ⟨p,h,d,by omega,by omega,by omega,by omega,by omega⟩
  by_cases a11 : 2^85≤x+1
  · obtain ⟨p,h,d,u⟩ := step a11 (match_center_eleven_fine lt same div)
    exact ⟨p,h,d,by omega,by omega,by omega,by omega,by omega⟩
  by_cases a10 : 2^47≤x+1
  · obtain ⟨p,h,d,u⟩ := step a10 (match_center_ten_fine lt same div)
    exact ⟨p,h,d,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨p,h,d,u⟩ := match_ratio_at_least_ten lt same div
  exact ⟨p,h,d,u,by omega,by omega,by omega,by omega⟩

#print axioms match_center_steps
end ErdosWoods.Three
