import Match.Power
import Three.BeneluxSmallMultiplier
import Three.BeneluxMatchHeight

/-!
# Center divisibility beyond two explicit heights

The spectral comparison and the two lower bounds have incompatible
exponents. After raising to the 67th power they leave gaps of
73·67 − 241·19 = 312 and 11·67 − 241·3 = 14, respectively.
-/

set_option autoImplicit false
set_option exponentiation.threshold 40000
namespace ErdosWoods.Three
open Benelux Benelux.Shared

private theorem compare_powers {X Y a b c d k r : ℕ}
    (low : a*X^k < b*Y^d) (high : Y^67 < 2^1967*X^241)
    (matchDeg : k*67=241*d+c)
    (numerical : b^67*(2^1967)^d ≤ a^67*(2^r)^c) : X<2^r := by
  have h := Nat.pow_lt_pow_left low (by decide : 67≠0)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,matchDeg,pow_add,Nat.mul_comm d 67,pow_mul Y] at h
  by_contra! ge
  apply h.not_ge
  calc
    _ ≤ b^67*(2^1967*X^241)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le _)
    _ = b^67*(2^1967)^d*X^(241*d) := by rw [mul_pow,←mul_assoc,←pow_mul X]
    _ ≤ a^67*(2^r)^c*X^(241*d) := Nat.mul_le_mul_right _ numerical
    _ ≤ a^67*X^c*X^(241*d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _))
    _ = _ := by rw [mul_assoc,Nat.mul_comm (X^c)]

theorem match_center_ten {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10) : x+1<2^128 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have start := dividing_start hx lt same l m r
  obtain ⟨s,_,eq⟩ := dividing_gap_1155 (by omega) lt same l m r
  have low := (Dividing.Tenth.center_lower hx lt same l m r eq cap).2
  exact compare_powers (a:=1) (b:=2^37) (d:=19) (c:=312) (k:=73)
    (by rw [one_mul];exact low) (match_power_tight same) (by decide) (by decide +kernel)

theorem match_center_eleven {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^11) : x+1<2^446 :=
  compare_powers (c:=14) (Dividing.center_lower_11 lt same div cap)
    (match_power_tight same) (by decide) (by decide +kernel)

private theorem multiplier_size {x y s : ℕ} (low : 1000≤x)
    (lt : x<y) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    100*s*(x+1)^3 < 201*(y+1) := by
  have h := Nat.mul_le_mul_right s (show 200*(x+1)^3 ≤ 201*(x*(x+1)*(x+2)) by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
    zify
    linarith only [Nat.cast_nonneg (α:=ℤ) k, sq_nonneg (k:ℤ),
      pow_nonneg (Nat.cast_nonneg (α:=ℤ) k) 3])
  linarith only [h,gap,Nat.sub_add_cancel lt.le,Nat.zero_le x]

private theorem endpoint_size {X Y s : ℕ} (v : 100*s*X^3 < 201*Y)
    (m : X^2<2^163*s^3) (xp : 0<X) :
    X^11< (9*2^163)*Y^3 := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^3))
  calc
    _ = X^2*(100^3*(X^3)^3) := by ring
    _ < 2^163*s^3*(100^3*(X^3)^3) :=
      Nat.mul_lt_mul_of_pos_right m (by positivity)
    _ = 2^163*(100*s*X^3)^3 := by ring
    _ < 2^163*(201*Y)^3 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left v (by decide)) (by decide)
    _ = 201^3*(2^163*Y^3) := by ring
    _ ≤ (100^3*9)*(2^163*Y^3) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem match_endpoint_seventeen {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (left : y∣x^17) (right : y+2∣(x+2)^17) : x+1<2^1217 := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have large := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  obtain ⟨U,u⟩ := l
  obtain ⟨W,w⟩ := r
  have h : 2*U=2+s*((x+1)*(x+1+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [u,det]
  have k : 2*W=2+s*((x+1)*(x+1-1)) := by
    rw [Nat.add_sub_cancel]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [w,det]
  obtain ⟨_,_,cp,_⟩ := endpoint_support hx lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset u w gap
  have a : U∣(x+1-1)^16 := by
    rw [u,pow_succ' x 16] at left
    rw [Nat.add_sub_cancel]
    exact Nat.dvd_of_mul_dvd_mul_left hx left
  have b : W∣(x+1+1)^16 := by
    rw [w,pow_succ' (x+2) 16] at right
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+2) right
  have m := Dividing.Ends.Seventeen.large_multiplier (by omega) lo cp h k a b
  have bnd := endpoint_size (multiplier_size large lt gap) m (by omega)
  exact compare_powers (a:=1) (b:=9*2^163) (k:=11) (d:=3) (c:=14)
    (by rw [one_mul];exact bnd) (match_power_tight same) (by decide) (by decide +kernel)

#print axioms match_endpoint_seventeen

#print axioms match_center_ten
#print axioms match_center_eleven
end ErdosWoods.Three
