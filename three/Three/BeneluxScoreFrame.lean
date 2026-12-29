import Three.BeneluxEdgeSieve
import Three.BeneluxScorePrimes
import Three.BeneluxScoreDivides

/-!
# Scaling the gap when all three columns divide

For a matching triple with x+i dividing y+i in all three positions,
write H = gcd(x,2) and C for the common reduced gap. The center
equation has coefficients H and C. The same C controls both endpoints.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced Descent

theorem dividing_frame {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ L s : ℕ, Centre (x+1) (y+1) L (x.gcd 2) (commonGap x y) ∧
      Jump (x+1) (y+1) (spread (x.gcd 2) (commonGap x y)) ∧
      2*(y-x) = x*(x+1)*(x+2)*s ∧
      ((x.gcd 2 = 1 ∧ s = 2*commonGap x y ∧ 19 ≤ commonGap x y) ∨
       (x.gcd 2 = 2 ∧ s = commonGap x y ∧ Odd (x+1))) := by
  have xp : 0 < x := by omega
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have det := determinant_identity x y
  rw [Nat.gcd_eq_left l,Nat.gcd_eq_left m,Nat.gcd_eq_left r,Nat.gcd_self_add_right] at det
  have hp := Nat.gcd_pos_of_pos_left 2 xp
  obtain ⟨L,hL⟩ : x.gcd 2 ∣ x*(x+2) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have c : Centre (x+1) (y+1) L (x.gcd 2) (commonGap x y) := by
    constructor
    · have l' := Nat.Coprime.of_dvd_left l (show y.Coprime (y+1) by simp)
      have r' := Nat.Coprime.of_dvd_left r (show (y+2).Coprime (y+1) by
        exact (show (y+1).Coprime (y+1+1) by simp).symm)
      exact Nat.Coprime.of_dvd_left ⟨x.gcd 2, hL.trans (mul_comm _ _)⟩ (l'.mul_left r')
    · rw [Nat.gcd_eq_left m,mul_assoc,mul_comm L,←hL]
      ring
    · rw [Nat.gcd_eq_left m]
      have t : (x+1)*L*commonGap x y = y-x := by
        apply Nat.eq_of_mul_eq_mul_left hp
        calc
          _ = x*(x+2)*(x+1)*commonGap x y := by rw [hL];ring
          _ = _ := by rw [mul_right_comm x,det]
      omega
  have cap : ¬ y+1 ∣ (x+1)^4 := by
    intro h
    have sq := (Mixed.fourth xp lt a b (.inl ⟨l,h⟩)).1
    exact centre_ne (m:=2) (n:=1) xp lt same (by decide) (by rw [pow_one,sq])
  have jump := c.fourth (by omega) (by omega) b cap
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right x 2) with e|e
  · have odd : Odd x := by
      rw [Nat.odd_iff]
      have ne : ¬ 2 ∣ x := fun d => by
        have := Nat.dvd_gcd d (dvd_refl 2)
        omega
      omega
    have bad : oddGcd x y < upperG x y := by
      rw [Nat.odd_iff] at odd
      unfold upperG oddGcd
      rw [Nat.gcd_eq_left l,Nat.gcd_eq_left r,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ x),
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ x+2)]
      simp
    have lo := odd_nineteen hx lt a b l m odd bad
    have left := (overlaps (y:=y) xp).1
    unfold overlap at left
    rw [Nat.gcd_eq_left l,Nat.gcd_eq_left r,Nat.gcd_self_add_right,e,mul_one] at left
    rw [left,mul_comm 19] at lo
    refine ⟨L,2*commonGap x y,c,jump,?_,.inl ⟨e,rfl,Nat.le_of_mul_le_mul_left lo (by omega)⟩⟩
    rw [e,one_mul] at det
    rw [←det]
    ring
  rw [e] at det
  have ev := Nat.gcd_dvd_left x 2
  rw [e] at ev
  exact ⟨L,commonGap x y,c,jump,det.symm,.inr ⟨e,rfl,by rw [Nat.odd_iff];omega⟩⟩

theorem dividing_gap_51 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 51 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨L,s,cent,jump,eq,side⟩ := dividing_frame hx lt same l m r
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  exact ⟨s,gap_sieve (by omega) m cent jump cp side (endpoint_primes hx lt same l r eq),eq⟩

#print axioms dividing_gap_51
end ErdosWoods.Three.Benelux.Shared
