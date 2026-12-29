import Three.Benelux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous cubic caps

Suppose b divides a³ and b+1 divides (a+1)³. Write x,y for these two
quotients and put T = y-x and Z = 3x-(a-1)T. The integer 9Z-T² is positive
and cannot be 1 modulo 3. This constrains b even with no support conditions
and with neither smaller entry required to divide the larger one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.CubicCaps

/-- Two integral coordinates for simultaneous cubic divisibility. -/
theorem coordinates {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^3) :
    ∃ t z : ℕ, t*(b*(b+1)) + a^3 = (3*a^2+3*a+1)*b ∧
      z*(b*(b+1)) = a^3*(a+2)+(2*a+1)*b := by
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  have bp : 0 < b := ha.trans lt
  let B := b*(b+1)
  have pos : 0 < B := Nat.mul_pos bp (Nat.succ_pos b)
  have xB : x*B = a^3*(b+1) := by unfold B; rw [hx]; ring
  have yB : y*B = (a+1)^3*b := by unfold B; rw [hy]; ring
  have xy : x ≤ y := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have ab := Nat.mul_le_mul_left (a^2) lt.le
    nlinarith only [xB, yB, ab, Nat.zero_le (a*b), Nat.zero_le (a^2*b), bp]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le xy
  rw [ht,add_mul] at yB
  have tB : t*B + a^3 = (3*a^2+3*a+1)*b := by nlinarith only [xB,yB]
  have zz : (3*x+t)*B = (a*t)*B + (a^3*(a+2)+(2*a+1)*b) := by
    nlinarith only [xB, tB, congrArg (fun k => a*k) tB]
  have low : a*t ≤ 3*x+t := by
    apply Nat.le_of_mul_le_mul_right _ pos
    exact zz.symm ▸ Nat.le_add_right _ _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le low
  rw [hz, add_mul] at zz
  exact ⟨t,z,tB,Nat.add_left_cancel zz⟩

private theorem two {t z n : ℕ} (hn : 0 < n) (eq : 9*z = t^2+n) : 2 ≤ n := by
  have h : t^2 % 3 = 0 ∨ t^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have h' := Nat.mod_lt t (by decide : 0 < 3)
    rcases (show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega) with h|h|h <;>
      rw [h] <;> decide
  omega

/-- The exact positive remainder, before bounding any lower-order terms. -/
theorem remainder {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^3) :
    ∃ n : ℕ, 2 ≤ n ∧ n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b := by
  obtain ⟨t,z,ht,hz⟩ := coordinates ha lt left right
  have quad : t^2*(b*(b+1))^2 + 2*a^3*((3*a^2+3*a+1)*b) =
      ((3*a^2+3*a+1)*b)^2 + a^6 := by
    rw [←ht]
    ring
  have balance : 9*z*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      t^2*(b*(b+1))^2 + ((18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) := by
    nlinarith only [quad, congrArg (fun k => k*(b*(b+1))) hz]
  have bp : 0 < b := ha.trans lt
  have high : t^2 < 9*z := by
    apply Nat.lt_of_mul_lt_mul_right (a := (b*(b+1))^2)
    have h : 15*a^2*b^2 + a^6 < (18*a+9)*b^3 + (12*a+8)*b^2 +
        (6*a^5+15*a^4+20*a^3)*b := by
      nlinarith only [Nat.mul_le_mul_left (15*a*b^2) lt.le,
        Nat.mul_le_mul_left (a^5) lt.le, Nat.pow_pos bp (n:=3), Nat.zero_le (a*b^3),
        Nat.zero_le (a*b^2), Nat.zero_le (b^2), Nat.zero_le (a^5*b), Nat.zero_le (a^4*b),
        Nat.zero_le (a^3*b)]
    omega
  obtain ⟨n,h⟩ := Nat.exists_eq_add_of_le high.le
  refine ⟨n,two (by omega) h,?_⟩
  rw [h,add_mul,add_assoc,add_assoc] at balance
  simpa only [add_assoc] using Nat.add_left_cancel balance

/-- If both valuations are capped by three times their original values
at every prime, the larger start has order at most a^(5/3). -/
theorem size {a b : ℕ} (ha : 1000 ≤ a) (lt : a < b)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^3) : b^3 < 4*a^5 := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  obtain ⟨n, hn, eq⟩ := remainder pa lt left right
  by_contra! hi
  have big : 100*a ≤ b := by
    by_contra! h
    have h₁ := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    have h₂ := Nat.mul_le_mul_right (a^3) (Nat.pow_le_pow_left ha 2)
    nlinarith only [hi, h₁, h₂, Nat.pow_pos pa (n:=3)]
  have low : 5*((18*a+9)*b^3 + (12*a+8)*b^2) ≤ b^4 := by
    have h : 12*a+8 ≤ 20*b := by omega
    nlinarith only [Nat.mul_le_mul_right (b^2) h,
      Nat.mul_le_mul_right (b^3) (show 5*(18*a+9+20) ≤ b by omega)]
  have lead : (6*a^5+15*a^4+20*a^3)*b ≤ 7*a^5*b := by
    apply Nat.mul_le_mul_right
    nlinarith only [Nat.mul_le_mul_right (a^4) ha,
      Nat.mul_le_mul_right (a^3) ha, Nat.zero_le (a^3)]
  have lhs : 2*b^4 ≤ n*(b*(b+1))^2 := by
    calc
      _ = 2*(b*b)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
  nlinarith only [eq, lhs, low, lead, Nat.mul_le_mul_right b hi,
    Nat.zero_le (a^2*b^2), Nat.zero_le (a^6), Nat.pow_pos pb (n:=4)]

#print axioms coordinates
#print axioms remainder
#print axioms size

end ErdosWoods.Three.Benelux.CubicCaps
