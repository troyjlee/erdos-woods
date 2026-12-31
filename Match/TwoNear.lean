import Match.TwoResidue

/-!
# Excluding cofactor prime powers near multiples of powers of the base

No comparison between the exponents of the two powers of p is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
open Benelux
open private selected_size from Match.ConcentrationPowers

private theorem near_square {L t M c : ℕ} (tp : 0<t) (width : 2*c≤M) (lp : 2≤L)
    (neighbor : L=t*M+c ∨ L+c=t*M) :
    M≤L^2 ∧ L≤(t+1)*M ∧ L^2 ≡ c^2 [MOD M] := by
  have le := Nat.le_mul_of_pos_left M tp
  refine ⟨?_,by rw [Nat.succ_mul];omega,?_⟩
  · rw [sq]
    exact le_trans (by omega : M≤2*L) (Nat.mul_le_mul_right _ lp)
  rcases neighbor with h|h
  · apply Nat.ModEq.pow 2
    rw [h];simp [Nat.ModEq]
  apply Nat.ModEq.add_right_cancel' (L*c)
  rw [sq,sq,←mul_add,show c*c+L*c=(L+c)*c by ring,h]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left M t) L)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left M t) c)).symm

theorem match_two_near {x y p e q m k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k) (tp : 0<t) (cp : 0<c)
    (shape : x+1=p^e*q^m) (width : 2*c≤p^k)
    (neighbor : q^m=t*p^k+c ∨ q^m+c=t*p^k) :
    x+1<2^324 ∨ (m=1 ∧ 2^22<(t+1)*c^2 ∧ x+1<2^214*((t+1)*c^2)^5) := by
  rcases lt_or_ge (x+1) (2^324) with ok|high
  · exact .inl ok
  have lp := hq.two_le.trans (Nat.le_self_pow mp.ne' q)
  obtain ⟨size,le,eq⟩ := near_square tp width lp neighbor
  have rel : (1:ℤ)*(↑(q^m):ℤ)^2 ≡ (↑(c^2):ℤ) [ZMOD ↑(p^k)] := by
    rw [one_mul,←Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr eq
  have pos : 0<(↑(c^2):ℤ) := by positivity
  have one : 1≤(p^e)^2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  obtain ⟨m1,de,up⟩ := match_two_residue lt same div high hp hq ep mp kp shape size
    (by decide : 0<1) one (A:=c^2) (a:=(↑(c^2):ℤ)) (by omega) le_rfl rel
  have sel := Excess.selected lt same div high hp hq mp shape ((Nat.le_self_pow kp.ne' _).trans size)
  have small := selected_size lt same div hp (show p^e∣x+1 from ⟨q^m,shape⟩) sel
  refine .inr ⟨m1,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p^k)
    exact de.trans_le ((Nat.mul_le_mul_right _ le).trans_eq (by ring))
  have xp : 0<x+1 := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=(x+1)^4)
  calc
    _ = (x+1)^5 := by ring
    _ = (p^e)^5*(q^m)^5 := by rw [shape,mul_pow]
    _ ≤ (p^e)^5*((t+1)*p^k)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = (p^e)^5*(p^k)^5*(t+1)^5 := by ring
    _ < (2^59*(x+1))*(2^155*(x+1)^3*(c^2)^5)*(t+1)^5 :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_lt_of_le small up.le (by positivity)) (by positivity)
    _ = _ := by ring

theorem match_two_neighbors {x y p e q m k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (kp : 0<k)
    (shape : x+1=p^e*q^m) (neighbor : q^m=p^k+1 ∨ q^m+1=p^k) :
    x+1<2^324 ∧ e+k≤324 := by
  have width : 2*1≤p^k := hp.two_le.trans (Nat.le_self_pow kp.ne' _)
  have small := match_two_near lt same div hp hq ep mp kp (by decide : 0<1)
    (by decide : 0<1) shape width (by simpa only [one_mul] using neighbor)
  have z := small.resolve_right (by rintro ⟨_,t,_⟩;norm_num at t)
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
    2^324 ≤ p^324 := Nat.pow_le_pow_left hp.two_le _
    _ ≤ p^(e+(k-1)) := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ x+1 := by rw [pow_add,shape];exact Nat.mul_le_mul_left _ low

#print axioms match_two_near
#print axioms match_two_neighbors
end ErdosWoods.Three
