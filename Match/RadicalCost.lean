import Match.ExcessCost

/-!
# Retaining the radical of the smaller center in the excess estimate

Each repeated prime factor of X contributes to the bound for the
multiplier. We keep that contribution for use with the shifted gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2100
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders
open Real ConcentratedSupport
open private nine_excess from Match.HighLong

namespace RadicalExcess
variable {x y s : ℕ}

theorem cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) :
    let E := tenExcess (x+1) (y+1)
    8104021345108*log s +
      834376740208*(log ((x:ℝ)+1) - log (rad (x+1))) ≤ 2707421172194*log ((x:ℝ)+1) +
      820410560028*log E + 160760000000000 := by
  intro E
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap big
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready ninthValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,ninthRates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have paid' := nine_excess (by omega : 0<x+1) (by omega : 0<y+1)
    (same 1 (by decide)) (tenExcess_cap _ _) (tenExcess_pos (by omega))
  have mid := log_rad_le (by omega : 0<x+1)
  norm_num only [Nat.cast_succ] at paid' mid
  unfold E
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,paid',mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

end RadicalExcess

#print axioms RadicalExcess.cost
end ErdosWoods.Three
