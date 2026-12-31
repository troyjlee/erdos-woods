import Match.Boundary
import Match.FineTen
import Three.BeneluxTenCap

/-!
# A prime with a tenfold increase in the center valuation

In the remaining case Y ∣ X¹⁰ at least one prime attains equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three
open Benelux
variable {x y : ℕ}

theorem match_ratio_at_least_ten (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 10*(x+1).factorization p ≤ (y+1).factorization p := by
  by_contra! low
  have ten : y+1∣(x+1)^10 := by
    by_contra bad
    obtain ⟨p,pr,pd,h⟩ := ratio_of_exclusion same (j:=1) (k:=10) (by simpa using bad)
    have := low p pr pd
    omega
  obtain ⟨s,V,B,lo,form,prod,fresh,_,_,_,start,gap⟩ := center_data_gap lt same div
    (by decide : 0<1) (by decide : 9≤9*1) (by simpa using ten)
  have v : y+1=(x+1)*V := by
    linarith only [gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) form,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<(x+1)^9))
  have strict : Dividing.Tenth.Locator.Ten.Strict (x+1) V := by
    intro q qr qd
    have u := low q qr qd
    rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at u
    omega
  obtain ⟨p,pr,pd,hi⟩ := match_strict_29_3 lt same div
  rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at hi
  exact Dividing.Tenth.Locator.Ten.impossible (by omega) lo form prod fresh strict pr pd
    (by omega) (gap_ten_strict lt same div low gap) (gap_ten_strict_first lt same div low gap)
    (gap_ten_strict_second lt same div low gap) (fun _ => gap_ten_strict_even lt same div low gap)

theorem match_center_ten_exact (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10) :
    x+1<2^47 ∧
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ (y+1).factorization p = 10*(x+1).factorization p := by
  obtain ⟨p,pr,pd,h⟩ := match_ratio_at_least_ten lt same div
  have le := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
  exact ⟨match_center_ten_fine lt same div cap,p,pr,pd,le.antisymm h⟩

#print axioms match_ratio_at_least_ten
#print axioms match_center_ten_exact
end ErdosWoods.Three
