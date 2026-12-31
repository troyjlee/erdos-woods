import Three.BeneluxConcentrationResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No small rational representative of a center at a large prime power

The equality s a² = (s−2) b² would put a square strictly between
two consecutive squares. The same obstruction applies modulo a
common divisor of V and (bX)²−a² if it exceeds both sides.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Concentration
open private center_quotient_power from Three.BeneluxConcentrationGap
variable {s a b X V p r : ℕ}

theorem nonsquare (low : 2<s) (bp : 0<b) : s*a^2≠(s-2)*b^2 := by
  intro eq
  have id : (s*a)^2=b^2*(s*(s-2)) := by
    rw [mul_pow,pow_two s,mul_assoc,eq];ring
  have d : b∣s*a := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (by rw [id];exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := d
  rw [hk,mul_pow] at id
  have k2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos bp (n:=2)) id
  have t : s-2+2=s := by omega
  have bottom : (s-2)^2<k^2 := by
    rw [k2,pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have top : k^2 < (s-1)^2 := by
    rw [k2,show s-1=s-2+1 by omega]
    linarith only [congrArg (fun u => u*(s-2)) t]
  have one := lt_of_not_ge (fun h => bottom.not_ge (Nat.pow_le_pow_left h 2))
  have two := lt_of_not_ge (fun h => top.not_ge (Nat.pow_le_pow_left h 2))
  omega

theorem far (low : 2<s) (bp : 0<b) (gap : 2*V+(s-2)=s*X^2)
    (same : (b*X)^2 ≡ a^2 [MOD p^r]) {k : ℕ} (dv : p^k∣V)
    (lim : s*(max a b)^2 < p^r) : p^k≤s*(max a b)^2 := by
  by_contra! bad
  let M := p^(min k r)
  have big : s*(max a b)^2<M := by
    unfold M
    rcases min_choice k r with h|h <;> rw [h] <;> assumption
  have v : M∣V := (Nat.pow_dvd_pow _ (min_le_left _ _)).trans dv
  have c : (s-2)*b^2 ≡ s*a^2 [MOD M] := by
    have u : s*X^2 ≡ s-2 [MOD M] := by
      rw [←gap]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right v 2)).add_right (s-2)
        |>.trans (by simp [Nat.ModEq])
    have t := (u.mul_right (b^2)).symm
    rw [show s*X^2*b^2=s*(b*X)^2 by ring] at t
    exact t.trans ((same.of_dvd (Nat.pow_dvd_pow _ (min_le_right _ _))).mul_left s)
  have l : (s-2)*b^2<M := lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.sub_le s 2) (Nat.pow_le_pow_left (le_max_right a b) 2)) big
  have u : s*a^2<M := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left a b) 2)) big
  rw [Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt u] at c
  exact nonsquare low bp c.symm

theorem excess_far {Y : ℕ} (pr : p.Prime) (xp : 0<X) (yp : 0<Y)
    (v : Y=X*V) (dx : p∣X) (low : 2<s) (bp : 0<b)
    (gap : 2*V+(s-2)=s*X^2) (same : (b*X)^2 ≡ a^2 [MOD p^r])
    (lim : s*(max a b)^2 < p^r)
    (large : 1<p^((tenExcess X Y).factorization p)) :
    2^9*p^((tenExcess X Y).factorization p)≤s*(max a b)^2 := by
  have dv := center_quotient_power pr xp yp v dx large le_rfl
  have result := far low bp gap same dv lim
  rw [pow_add] at result
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pr.two_le _)).trans result

#print axioms excess_far
end ErdosWoods.Three.Benelux.Concentration
