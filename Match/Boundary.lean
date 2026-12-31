import Match.Third
import Match.FineThird
import Three.BeneluxBoundary

/-! # A uniform center ratio strictly greater than 29/3 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three
open Benelux
variable {x y : ℕ}

theorem match_no_center_29_3 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y+1)^3∣(x+1)^29 := by
  intro c
  obtain ⟨p,pr,_,pair⟩ := match_center_29_3 lt same div c
  obtain ⟨s,V,B,lo,form,prod,fresh,cap,_,_,start,gap⟩ := center_data_gap lt same div
    (by decide : 0<3) (by decide : 26≤9*3) c
  have v : y+1=(x+1)*V := by
    linarith only [gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) form,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<(x+1)^9))
  rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at pair
  exact Dividing.Tenth.Locator.Boundary.impossible (by omega) lo form prod fresh pr cap
    (by omega) (gap_boundary lt same div c gap) (gap_boundary_first lt same div c gap)
    (gap_boundary_second lt same div c gap)

theorem match_strict_29_3 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 29*(x+1).factorization p < 3*(y+1).factorization p := by
  exact ratio_of_exclusion same (match_no_center_29_3 lt same div)

#print axioms match_no_center_29_3
#print axioms match_strict_29_3
end ErdosWoods.Three
