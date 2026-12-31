import Match.Adjacent
import Three.BeneluxConcentrationLong
import Three.BeneluxConcentrationCube
import Three.BeneluxConcentrationFourth

/-!
# Periods and rational approximations at the prime absent from the quotient

The same gap multiplier and exponent govern the two endpoint orders,
the signed periods at q and the distance to multiples of powers of p.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 900
namespace ErdosWoods.Three
open Benelux Benelux.Concentration

open private smaller from Match.TwoPure

theorem match_two_periods {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q) :
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^98*s<q ∧ y+1=(x+1)*p^j ∧
      (∀ k : ℕ, 0<k → p^(2*k) ≡ 1 [MOD q] →
        j<k ∧ q≤(s-2)*p^(k-j)+2 ∧ (x+1)^2*q<2*p^k ∧
        (8*s*(s-2)^2≤q*(p^e)^4 → (x+1)^2*q^2<20*p^k)) ∧
      (∀ a b k : ℕ, 0<a → 0<b → a<q →
        2^96<a^2*Nat.dist (b*q) (a*p^k) ∨ q<5*b*Nat.dist (b*q) (a*p^k)) ∧
      (∀ k t : ℕ, j=2*e+3*k → s≠2+2*(p^e)^2*t^3) ∧
      (∀ k t : ℕ, j=2*e+4*k → s≠2+8*(p^e)^2*t^4) := by
  obtain ⟨one,s,j,lo,gap,_,v,_⟩ := match_two_orders lt same div high hp hq ep mp shape orient
  have sel := Excess.selected lt same div high hp hq mp shape
    ((orient.trans (Nat.le_self_pow mp.ne' q)).trans (Nat.le_self_pow (by decide : 2≠0) _))
  have part := PowerSpacing.selected_part hp shape sel
  rw [one,pow_one] at shape
  have far : 2^98*s<q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^e)
    rw [←shape,mul_comm]
    exact (Nat.mul_le_mul_left _ part).trans_lt
      ((match_multiplier_ninth lt same div gap (by omega)).2 high)
  have pq : p≠q := by
    have l := Nat.le_self_pow ep.ne' p
    intro eg
    rw [←eg] at shape
    have small := smaller shape (by omega)
      ((Nat.pow_le_pow_left part 5).trans_lt (match_high_upper lt same div).2)
    exact small.not_ge l
  have eq := Excess.form lt v (by omega) gap
  refine ⟨one,s,j,lo,gap,far,v,?_,?_,?_,?_⟩
  · intro k kp period
    obtain ⟨later,dist,size⟩ := neutral_period lt same div hp hq pq shape (by omega) gap
      (by omega) v kp period
    refine ⟨later,dist,size,?_⟩
    intro cost
    have norm : (p^e)^2∣s-2 := by
      have sq := Excess.square_le (by omega) (by omega) eq
      have dv : (p^e)^2∣p^j := by
        rw [←pow_mul]
        apply Nat.pow_dvd_pow
        apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
        rw [pow_mul]
        exact (Nat.pow_le_pow_left (show p^e≤x+1 by
          rw [shape];exact Nat.le_mul_of_pos_right _ hq.pos) _).trans sq
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv 2)).mpr
      rw [eq,shape,mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨t,ht⟩ := norm
    have short : 8*s*t^2≤q := by
      rw [ht,mul_pow,←pow_mul,show 2*2=(4:ℕ) by decide,mul_comm ((p^e)^4),
        ←mul_assoc] at cost
      exact Nat.le_of_mul_le_mul_right cost (Nat.pow_pos (Nat.pow_pos hp.pos))
    rw [mul_comm 2,pow_mul] at period
    have hit := (Nat.modEq_iff_dvd' (show 1≤(p^k)^2 from
      Nat.pow_pos (Nat.pow_pos hp.pos))).mp period.symm
    exact period_fourth hp hq pq shape (by omega) eq later hit ht short
  · intro a b k ap bp aq
    rcases prime_cofactor_alternative hp hq pq shape (by omega) eq ap bp aq k with h|h
    · left
      apply Nat.lt_of_mul_lt_mul_left (a:=4*s)
      rw [show 4*s*2^96=2^98*s by ring,←mul_assoc]
      exact far.trans h
    exact .inr h
  · intro k t idx norm
    exact cofactor_cube hp.pos hq shape eq (by omega) idx norm
  · intro k t idx norm
    have tp : 0<t := by
      by_contra! h
      rw [show t=0 by omega] at norm
      norm_num at norm
      omega
    exact cofactor_fourth hp.pos hq shape eq (by omega) idx tp norm

#print axioms match_two_periods
end ErdosWoods.Three
