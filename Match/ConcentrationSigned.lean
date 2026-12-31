import Match.ConcentrationJoint

/-! # Transferring signed congruences to all-dividing matches -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
open Benelux Benelux.Concentration

theorem match_concentration_signed {x y p e L k A b : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (center : x+1=p^e*L)
    (bp : 0<b) (bs : b≤(p^e)^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)])
    (small : 2^7*A≤(p^e)^7) (high : (x+1)^2*A^3≤(p^k)^3) :
    let E := tenExcess (x+1) (y+1)
    x+1 < 2^454*(E/p^(E.factorization p))^5 := by
  intro E
  by_contra! big
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨nz,u,w⟩ := SinglePrime.strong lt same div hp gap (by omega) big
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have pos : 0<E.factorization p :=
    Nat.pos_of_ne_zero (fun h => by change 1<p^(E.factorization p) at nz;rw [h,pow_zero] at nz;omega)
  have le := (hp.pow_dvd_iff_le_factorization xp.ne').mp (show p^e∣x+1 from ⟨L,center⟩)
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  have dvd : p^(9*e+E.factorization p)∣V := by
    apply (hp.pow_dvd_iff_le_factorization vp.ne').mpr
    unfold E at pos ⊢
    rw [tenExcess_factorization xp yp,v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply] at pos ⊢
    omega
  exact cofactor_scaled (by omega) (Excess.form lt v (by omega) gap)
    center dvd bp bs left right rel small high w u

theorem match_concentration_ends {x y T : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^454≤x+1)
    (side : y=x*T ∨ y+2=(x+2)*T) :
    let P := highPart (x+1) (y+1)
    let E := tenExcess (x+1) (y+1)
    (T:ℤ) ≡ a [ZMOD ↑(P^9*E)] → P^11 < 2^9*a.natAbs^2 := by
  intro P E rel
  obtain ⟨s,lo,gap,ds,_⟩ := high_data lt same div
  obtain ⟨V,v⟩ := div 1 (by decide)
  have ps : P^2≤s := (Nat.le_of_dvd (by omega : 0<s-2) ds).trans (Nat.sub_le _ _)
  have pl : 3≤P := (match_high_split lt same div).1
  have d : P^9*E∣V := Excess.paid v (dvd_refl _)
  have size : s<2^7*E := (Excess.heights lt same div (by omega) gap).2.2 large
  have sides : (x+1)*V+1=(x+1+1)*T ∨ (x+1)*V+T=(x+1)*T+1 := by
    rw [←v]
    rcases side with h|h
    · right;rw [h];ring
    left;exact h
  apply endpoint_scaled (by omega) (Excess.form lt v (by omega) gap) d sides rel pl ps
  exact (Nat.mul_lt_mul_of_pos_right size (show 0<P^9 by positivity)).trans_eq (by ring)

#print axioms match_concentration_signed
#print axioms match_concentration_ends
end ErdosWoods.Three
