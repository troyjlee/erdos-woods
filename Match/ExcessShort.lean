import Match.ExcessRatio

/-!
# A short residue forces excess away from one prime

Let E=D F with D the p-part. Once X ≥ 2^392 (AF)^5 the full
p-part in the quotient pays for the residue estimate through the
modulus 3^7 D, even when only a proper divisor of the p-part of X
has been removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3500
namespace ErdosWoods.Three
open Benelux Benelux.Concentration

namespace NineExcess

theorem nontrivial {X E F D A : ℕ} (ep : 0<E) (ap : 0<A) (split : E=F*D)
    (mass : X^8 < 2^1080*E^13) (high : 2^392*(A*F)^5≤X) : 1<D := by
  have dp := Nat.pos_of_mul_pos_left (split ▸ ep : 0<F*D)
  by_contra! small
  rw [show D=1 by omega,mul_one] at split
  subst F
  apply mass.not_ge
  calc
    _ ≤ (2^392)^8*(A*E)^(5*8) := Nat.mul_le_mul (by decide)
      ((Nat.pow_le_pow_right ep (by decide : 13≤5*8)).trans
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ap) _))
    _ = (2^392*(A*E)^5)^8 := by rw [mul_pow (2^392),pow_mul (A*E)]
    _ ≤ X^8 := Nat.pow_le_pow_left high _

end NineExcess

theorem match_concentration_short {x y p e L k A b : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (center : x+1=p^e*L)
    (bp : 0<b) (bs : b≤(p^e)^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)]) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    2^392*(A*F)^5≤x+1 → ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3 := by
  intro E F high
  let D := p^(E.factorization p)
  let u := (x+1).factorization p
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have es : 0<E := tenExcess_pos yp
  have ap : 0<A := by omega
  have split : E=F*D := (Nat.div_mul_cancel
    ((hp.pow_dvd_iff_le_factorization es.ne').mpr (le_refl (E.factorization p)))).symm
  have fp := Nat.pos_of_mul_pos_right (split ▸ es : 0<F*D)
  have big : 2^392≤x+1 :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos ap fp))).trans high
  have nz : 1<D := NineExcess.nontrivial es ap split (match_high_mass lt same div).1 high
  have de : 0<E.factorization p := by
    by_contra! h
    unfold D at nz
    rw [show E.factorization p=0 by omega,pow_zero] at nz
    omega
  have le : e≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp ⟨L,center⟩
  have sel : 10*u≤(y+1).factorization p := by
    unfold E at de
    rw [tenExcess_factorization xp yp] at de
    unfold u
    omega
  have pu : 3≤p^u := by
    rcases eq_or_lt_of_le hp.two_le with two|three
    · have d : 2∣highPart (x+1) (y+1) := by
        rw [two]
        exact (dvd_pow_self p (show u≠0 by omega)).trans (highPart_full hp sel)
      have eight := ((match_high_split lt same div).2.1 d).trans (highPart_dvd _ _)
      have ex : 3≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp
        (show p^3∣x+1 by rw [←two];exact eight)
      exact (by rw [←two];decide : 3≤p^3).trans (Nat.pow_le_pow_right hp.pos ex)
    exact (show 3≤p from three).trans (Nat.le_self_pow (by omega : u≠0) _)
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have size := NineExcess.transfer (match_excess_ratio lt same div gap (by omega)) split high ap fp
  have bound : s*A<p^(7*u+E.factorization p) := by
    rw [pow_add,mul_comm 7,pow_mul]
    exact size.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pu _))
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  have dvd : p^(9*u+E.factorization p)∣V := by
    apply (hp.pow_dvd_iff_le_factorization vp.ne').mpr
    unfold E at de ⊢
    unfold u
    rw [tenExcess_factorization xp yp,v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply] at de ⊢
    omega
  refine ⟨s,lo,gap,?_,?_⟩
  · let n := min k (7*u+E.factorization p)
    have pay : (p^e)^2*p^n∣V := by
      rw [←pow_mul,←pow_add]
      exact (Nat.pow_dvd_pow _ (show e*2+n≤9*u+E.factorization p by unfold n;omega)).trans dvd
    have close := cofactor_bound (by omega) (Excess.form lt v (by omega) gap)
      center pay bp bs left right (rel.of_dvd (Int.natCast_dvd_natCast.mpr
        (Nat.pow_dvd_pow p (show n≤k from min_le_left _ _))))
    rcases le_total k (7*u+E.factorization p) with l|h
    · rwa [show n=k from min_eq_left l] at close
    rw [show n=7*u+E.factorization p from min_eq_right h] at close
    omega
  have part := Nat.le_of_dvd (highPart_pos _ _) ((Nat.pow_dvd_pow p le).trans
    (highPart_full hp sel))
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ part) _).trans_lt
    (match_multiplier_ninth lt same div gap (by omega)).1

#print axioms match_concentration_short
end ErdosWoods.Three
