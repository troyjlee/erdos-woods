import Match.ExcessNear
import Three.BeneluxFourteenZero

/-!
# The part of Y above the thirteenth power of X

The sixth-power congruence has a single exceptional equality. The
neighboring-square argument for the fourteenth-power cap excludes it
even when an arbitrary additional factor B occurs on both sides.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.ThirteenExcess
open Benelux
open private near_mod from Match.ExcessNear
variable {X V B s Y : ℕ}

theorem arithmetic (large : 2≤X) (bp : 0<B) (lo : 1155≤s)
    (form : 2*V+(s-2)=s*X^2) (cap : V∣B*X^12) :
    X^2≤2^37*B^6 ∨ X^2≤6*B*s^4 := by
  let t := s-2
  have tp : 0<t := by unfold t;omega
  have sp : 0<s := by omega
  have te : t+2=s := by unfold t;omega
  have m : t ≡ s*X^2 [MOD V] := by rw [←form];simp [t,Nat.ModEq]
  have d : V∣B*t^6 := by
    apply ((Nat.ModEq.mul_left B (m.pow 6)).dvd_iff (dvd_refl V)).mpr
    rw [mul_pow,←pow_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right cap _
  obtain ⟨R,e⟩ := d
  have rp : 0<R := Nat.pos_of_mul_pos_left (e ▸ (by positivity : 0<B*t^6))
  have ne : R≠64*B := by
    intro eq
    have z : 64*V=t^6 := Nat.eq_of_mul_eq_mul_left bp (by rw [eq] at e;linarith only [e])
    exact Dividing.Fourteen.zero (by omega : 4≤t) te form z
  have a : 2*V≡2 [MOD s] := by
    apply Nat.ModEq.add_right_cancel' t
    rw [show 2*V+t=s*X^2 from form,add_comm 2 t,te]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl s)).symm
  have q : t^6≡64 [MOD s] := by
    have f := near_mod (M:=s) (t:=1) (L:=t) (c:=2) (.inr (by omega))
    have u := f.pow 3
    rw [←pow_mul] at u
    exact u
  have b : 2*R≡2*(64*B) [MOD s] := by
    have z := (a.mul_right R).symm
    rw [mul_assoc 2 V,←e] at z
    rw [mul_comm 64 B]
    exact z.trans ((q.mul_left B).mul_left 2)
  have cut : s≤128*B ∨ s≤2*R := by
    by_contra! bad
    exact ne (Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      (b.eq_of_lt_of_lt bad.2 (by omega)))
  have v3 : s*X^2 ≤ 3*V := by
    have u := Nat.mul_le_mul_left s (Nat.pow_le_pow_left large 2)
    omega
  rcases cut with low|high
  · left
    have p : X^2 ≤ 3*B*s^5 := by
      apply Nat.le_of_mul_le_mul_left _ sp
      calc
        _ ≤ 3*V := v3
        _ ≤ 3*(V*R) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ rp)
        _ = 3*B*t^6 := by rw [←e];ring
        _ ≤ 3*B*s^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    calc
      _ ≤ 3*B*s^5 := p
      _ ≤ 3*B*(128*B)^5 := by gcongr
      _ = (3*128^5)*B^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  right
  apply Nat.le_of_mul_le_mul_left _ (show 0<s^2 by positivity)
  calc
    _ = s*(s*X^2) := by ring
    _ ≤ 2*R*(3*V) := Nat.mul_le_mul high v3
    _ = 6*(V*R) := by ring
    _ = 6*B*t^6 := by rw [←e];ring
    _ ≤ 6*B*s^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

theorem trade (xp : 0<X) (yp : 0<Y) (bp : 0<B) (cap : Y∣B*X^13)
    (v : Y=X*V) (gap : 2*V+(s-2)=s*X^2) :
    (tenExcess X Y)^4 ≤ s*X^2*B^3 := by
  let P := highPart X Y
  let E := tenExcess X Y
  have pp : 0<P := highPart_pos _ _
  have ep : 0<E := tenExcess_pos yp
  have d : E∣P^3*B := by
    apply (Nat.factorization_le_iff_dvd ep.ne' (by positivity)).mp
    intro p
    have a := (Nat.factorization_le_iff_dvd yp.ne' (by positivity)).mpr cap p
    rw [Nat.factorization_mul bp.ne' (by positivity),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at a
    unfold P E
    rw [Nat.factorization_mul (pow_ne_zero _ pp.ne') bp.ne',Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      tenExcess_factorization xp yp,highPart_factorization]
    split <;> omega
  have c : P^9*E∣V := by
    apply Nat.dvd_of_mul_dvd_mul_left xp
    rw [←v,←mul_assoc]
    exact highPart_excess xp yp ⟨V,v⟩
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp : 0<X*V)
  calc
    _ = E^3*E := by rw [show 4=3+1 by decide,pow_succ]
    _ ≤ (P^3*B)^3*E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (by positivity) d) _)
    _ = P^9*E*B^3 := by ring
    _ ≤ V*B^3 := Nat.mul_le_mul_right _ (Nat.le_of_dvd vp c)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

#print axioms arithmetic
#print axioms trade
end ErdosWoods.Three.ThirteenExcess
