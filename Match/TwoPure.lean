import Match.Neutral

/-!
# Pure center quotients from 2^58

The tenfold jump occurs on the smaller of the two prime powers.
The other prime is absent from the quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option exponentiation.threshold 900
namespace ErdosWoods.Three
open Benelux PowerSpacing

namespace PowerSpacing

private theorem smaller {X R L : ℕ} (shape : X=R*L) (high : 2^58≤X)
    (small : R^5<2^59*X) : R<L := by
  by_contra! h
  have tiny : X≤R^2 := by rw [shape,sq];exact Nat.mul_le_mul_left _ h
  have eq : X^5 < (2^59*X)^2 := by
    apply (Nat.pow_le_pow_left tiny 5).trans_lt
    rw [←pow_mul,mul_comm 2 5,pow_mul]
    exact Nat.pow_lt_pow_left small (by decide)
  apply eq.not_ge
  calc
    _ = 2^118*X^2 := by ring
    _ ≤ X^3*X^2 := Nat.mul_le_mul_right _ ((by decide : (2:ℕ)^118≤(2^58)^3).trans
      (Nat.pow_le_pow_left high _))
    _ = X^5 := by ring

theorem forced {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^58≤x+1)
    (hp : p.Prime) (hq : q.Prime) (shape : x+1=p^e*q^m) (orient : p^e≤q^m) :
    10*(x+1).factorization p≤(y+1).factorization p := by
  obtain ⟨t,ht,d,sel⟩ := match_ratio_at_least_ten lt same div
  rw [shape] at d
  rcases ht.dvd_mul.mp d with a|a
  · rwa [←(Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow a)]
  have tq := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow a)
  subst t
  have le := selected_part hq (shape.trans (mul_comm _ _)) sel
  have small := (Nat.pow_le_pow_left le 5).trans_lt (match_high_upper lt same div).2
  exact False.elim ((smaller (shape.trans (mul_comm _ _)) high small).not_ge orient)

end PowerSpacing

theorem match_two_pure {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^58≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e)
    (shape : x+1=p^e*q^m) (orient : p^e≤q^m) :
    10*(x+1).factorization p≤(y+1).factorization p ∧
    (x+1)^8<2^464*q^17 ∧ ∃ j : ℕ, y+1=(x+1)*p^j := by
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have sel := forced lt same div high hp hq shape orient
  have dp : p∣V := by
    have dx := (dvd_pow_self p ep.ne').trans (show p^e∣x+1 from ⟨q^m,shape⟩)
    have pos := hp.factorization_pos_of_dvd (by omega : x+1≠0) dx
    rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at sel
    exact Nat.dvd_of_factorization_pos (by omega : V.factorization p≠0)
  have cover : ∀ r : ℕ, r.Prime → r∣x+1 → r∣V ∨ r∣q := by
    intro r hr d
    rw [shape] at d
    rcases hr.dvd_mul.mp d with h|h
    · exact .inl ((hr.dvd_of_dvd_pow h).trans dp)
    exact .inr (hr.dvd_of_dvd_pow h)
  have nq : ¬q∣V := by
    intro d
    have cut := match_neutral lt same div v (by decide : 0<1)
      (fun r hr dr => .inl ((cover r hr dr).elim id (fun h => h.trans d)))
    rw [one_pow,mul_one] at cut
    exact cut.not_ge ((by decide : (2:ℕ)^464≤(2^58)^8).trans (Nat.pow_le_pow_left high _))
  refine ⟨sel,match_neutral lt same div v hq.pos cover,V.factorization p,?_⟩
  suffices pow : V=p^(V.factorization p) by rw [←pow];exact v
  apply Nat.eq_pow_of_factorization_eq_single vp.ne'
  ext r
  by_cases eq : r=p
  · subst r;simp
  rw [Finsupp.single_eq_of_ne eq]
  by_contra nz
  have mem : r∈V.primeFactors := Finsupp.mem_support_iff.mpr nz
  have pr := Nat.prime_of_mem_primeFactors mem
  have dr := Nat.dvd_of_mem_primeFactors mem
  have dy : r∣y+1 := by rw [v];exact dvd_mul_of_dvd_right dr _
  have dx := Nat.dvd_of_mem_primeFactors
    ((same 1 (by decide)).symm ▸ pr.mem_primeFactors dy (by omega) : r∈(x+1).primeFactors)
  rw [shape] at dx
  rcases pr.dvd_mul.mp dx with d|d
  · exact eq ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow d))
  exact nq (((Nat.prime_dvd_prime_iff_eq pr hq).mp (pr.dvd_of_dvd_pow d)) ▸ dr)

#print axioms match_two_pure
end ErdosWoods.Three
