import Match.Seventh
import Match.FineOddDescent
import Three.BeneluxFifth

/-! # A uniform center valuation ratio strictly above 48/5 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three
open Benelux
variable {x y : ℕ}

theorem match_center_48_5 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y+1)^5 ∣ (x+1)^48 := by
  intro c
  obtain ⟨s,V,B,lo,form,prod,fresh,cap,_,_,start,gap⟩ := center_data_gap lt same div
    (by decide : 0<5) (by decide : 43≤9*5) c
  have v : y+1=(x+1)*V := by
    linarith only [gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) form,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have jump : ¬V^7∣(x+1)^60 := by
    intro h
    apply match_center_67_7 lt same div
    rw [v,mul_pow,show 67=7+60 by decide,pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) h
  exact Dividing.Tenth.Locator.Fifth.fifth (by omega) lo form prod fresh jump cap
    (gap_fifth lt same div c gap) (gap_fifth_odd lt same div c gap)
    (fun _ => gap_fifth_descent lt same div c gap) (fun _ => gap_fifth_even lt same div c gap)

theorem match_ratio_48_5 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 48*(x+1).factorization p < 5*(y+1).factorization p := by
  exact ratio_of_exclusion same (match_center_48_5 lt same div)

#print axioms match_center_48_5
#print axioms match_ratio_48_5
end ErdosWoods.Three
