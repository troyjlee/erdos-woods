import Match.MultiplierNinth

/-! # Two-prime centers near multiples of powers, with no ordering assumption -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three
open Benelux Benelux.Concentration PowerSpacing
open private near_square from Match.TwoNear

theorem match_two_near_sharp {x y p e q m k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k) (tp : 0<t) (cp : 0<c)
    (shape : x+1=p^e*q^m) (width : 2*c≤p^k)
    (neighbor : q^m=t*p^k+c ∨ q^m+c=t*p^k) :
    (x+1)^2<2^158*(t*c^2+(c-1))^5 ∧
      (2^324≤x+1 → 2^98<t*c^2+(c-1)) := by
  let A := t*c^2+(c-1)
  have ap : 0<A := Nat.add_pos_left (Nat.mul_pos tp (Nat.pow_pos cp)) _
  rcases lt_or_ge (x+1) (2^61) with ok|high
  · refine ⟨?_,by omega⟩
    exact (Nat.pow_lt_pow_left ok (by decide : 2≠0)).trans_le
      (((by decide : ((2:ℕ)^61)^2≤2^158)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos ap)))
  have orient : p^e≤q^m := by
    by_contra! h
    have big := match_two_separation lt same div high hq hp mp (shape.trans (mul_comm _ _)) h.le
    have lo := Nat.le_self_pow kp.ne' p
    have st := Nat.le_mul_of_pos_left (p^k) tp
    omega
  obtain ⟨sel,_,j,v⟩ := match_two_pure lt same div (by omega) hp hq ep shape orient
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have lp := hq.two_le.trans (Nat.le_self_pow mp.ne' q)
  obtain ⟨size,_,eq⟩ := near_square tp width lp neighbor
  have rel : (1:ℤ)*(↑(q^m):ℤ)^2 ≡ (↑(c^2):ℤ) [ZMOD ↑(p^k)] := by
    rw [one_mul,←Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr eq
  have pos : 0<(↑(c^2):ℤ) := by positivity
  have one : 1≤(p^e)^2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  have g := Excess.form lt v (by omega) gap
  have lim := Excess.square_le (by omega) (by omega) g
  have dvd : (p^e)^2*p^k∣p^j := by
    have le := (Nat.mul_le_mul_left ((p^e)^2) size).trans
      (by rwa [←mul_pow,←shape] : (p^e)^2*(q^m)^2≤p^j)
    rw [←pow_mul,←pow_add] at le ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)
  have close := cofactor_bound (by omega) g shape dvd (by decide : 0<1) one
    (A:=c^2) (a:=(↑(c^2):ℤ)) (by omega) le_rfl rel
  have le : q^m≤s*A := by
    have u := Nat.mul_le_mul_left t (show p^k+1≤s*c^2 from close)
    rw [mul_add,mul_one,show t*(s*c^2)=s*(t*c^2) by ring] at u
    have b := Nat.le_mul_of_pos_left (c-1) (by omega : 0<s)
    unfold A
    rw [mul_add]
    omega
  let P := highPart (x+1) (y+1)
  have ub : x+1≤s*P*A := by
    calc
      _ = p^e*q^m := shape
      _ ≤ P*(s*A) := Nat.mul_le_mul (selected_part hp shape sel) le
      _ = s*P*A := by ring
  obtain ⟨joint,far⟩ := match_multiplier_ninth lt same div gap high
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=(x+1)^3)
    calc
      _ = (x+1)^5 := by ring
      _ ≤ (s*P*A)^5 := Nat.pow_le_pow_left ub _
      _ = (s*P)^5*A^5 := by rw [mul_pow]
      _ < 2^158*(x+1)^3*A^5 := Nat.mul_lt_mul_of_pos_right joint (by positivity)
      _ = _ := by unfold A;ring
  intro huge
  apply Nat.lt_of_mul_lt_mul_left (a:=s*P)
  rw [show s*P*2^98=2^98*s*P by ring]
  exact (far huge).trans_le ub

theorem match_two_neighbors_sharp {x y p e q m k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k)
    (shape : x+1=p^e*q^m) (neighbor : q^m=p^k+1 ∨ q^m+1=p^k) :
    x+1<2^79 ∧ e+k≤79 := by
  have width : 2*1≤p^k := hp.two_le.trans (Nat.le_self_pow kp.ne' _)
  have small := match_two_near_sharp lt same div hp hq ep mp kp (by decide : 0<1)
    (by decide : 0<1) shape width (by simpa only [one_mul] using neighbor)
  have z : x+1<2^79 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    simpa using small.1
  refine ⟨z,?_⟩
  have low : p^(k-1)≤q^m := by
    have step : p^(k-1)*2≤p^k := by
      calc
        _ ≤ p^(k-1)*p := Nat.mul_le_mul_left _ hp.two_le
        _ = _ := by rw [←pow_succ,show k-1+1=k by omega]
    omega
  by_contra! high
  apply z.not_ge
  calc
    2^79 ≤ p^79 := Nat.pow_le_pow_left hp.two_le _
    _ ≤ p^(e+(k-1)) := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ x+1 := by rw [pow_add,shape];exact Nat.mul_le_mul_left _ low

#print axioms match_two_near_sharp
#print axioms match_two_neighbors_sharp
end ErdosWoods.Three
