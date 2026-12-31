import Match.Fifth
import Three.BeneluxThird

/-!
# Exponent pairs on the boundary 29/3

If every center ratio is at most 29/3 then a prime realizes this bound
at (3,29) or (6,58). Thus the maximum ratio is always at least 29/3.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three
open Benelux
variable {x y : ℕ}

theorem match_center_29_3 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : (y+1)^3∣(x+1)^29) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      (((x+1).factorization p=3 ∧ (y+1).factorization p=29) ∨
       ((x+1).factorization p=6 ∧ (y+1).factorization p=58)) := by
  by_contra! none
  have partialBound (p : ℕ) (pr : p.Prime) (pd : p∣x+1) :
      3*(y+1).factorization p ≤ 29*(x+1).factorization p ∧
      ((x+1).factorization p ≤ 6 → 3*(y+1).factorization p < 29*(x+1).factorization p) := by
    have le := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
      Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at le
    have pos := pr.factorization_pos_of_dvd (by omega : x+1≠0) pd
    have no := none p pr pd
    exact ⟨le,by omega⟩
  obtain ⟨s,V,B,lo,form,prod,fresh,vc,_,_,start,gap⟩ := center_data_gap lt same div
    (by decide : 0<3) (by decide : 26≤9*3) cap
  have v : y+1=(x+1)*V := by
    linarith only [gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) form,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  obtain ⟨p,pr,pd,hi⟩ := match_ratio_48_5 lt same div
  have u := partialBound p pr pd
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<(x+1)^9))
  rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at hi u
  exact Dividing.Tenth.Locator.Third.third (by omega) lo form prod fresh pr vc
    (by omega) (by omega) (by omega) (gap_partial lt same div partialBound gap)
    (fun _ => gap_partial_descent lt same div partialBound gap)

theorem match_ratio_29_3 (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 29*(x+1).factorization p ≤ 3*(y+1).factorization p := by
  by_cases cap : (y+1)^3∣(x+1)^29
  · obtain ⟨p,pr,pd,h⟩ := match_center_29_3 lt same div cap
    exact ⟨p,pr,pd,by omega⟩
  obtain ⟨p,pr,pd,h⟩ := ratio_of_exclusion same cap
  exact ⟨p,pr,pd,h.le⟩

#print axioms match_center_29_3
#print axioms match_ratio_29_3
end ErdosWoods.Three
