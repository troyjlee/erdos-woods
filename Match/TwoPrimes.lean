import Match.ConcentrationJoint
import Match.ConcentratedSupportSelected

/-! # The remaining possibility for a center with two prime divisors -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
open Benelux
open private selected_size from Match.ConcentrationPowers

namespace Excess

theorem separated {X R q s : ℕ} (high : 2^324≤X) (center : X=R*q)
    (small : R^5<2^59*X) (upper : s^5<2^155*X^3) : 2^22*s<q := by
  have xp : 0<X := by omega
  have rp : 0<R := Nat.pos_of_mul_pos_right (center ▸ xp : 0<R*q)
  apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=R^5)
  calc
    _ = R^5*s^5*2^110 := by ring
    _ < (2^59*X)*(2^155*X^3)*2^110 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_le small upper.le (by positivity))
        (by positivity)
    _ = 2^324*X^4 := by ring
    _ ≤ X*X^4 := Nat.mul_le_mul_right _ high
    _ = R^5*q^5 := by rw [←mul_pow,←center];ring

theorem pure {x y p e q V s : ℕ}
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (hp : p.Prime) (hq : q.Prime) (center : x+1=p^e*q)
    (v : y+1=(x+1)*V) (lo : 2<s) (g : 2*V+(s-2)=s*(x+1)^2)
    (big : s<q) : V=p^(V.factorization p) := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have nq : ¬q∣V := by
    intro d
    have dx : q∣x+1 := by rw [center];exact dvd_mul_left _ _
    have dv : q∣s*(x+1)^2 := dvd_mul_of_dvd_right
      (dx.trans (dvd_pow_self _ (by decide : 2≠0))) _
    rw [←g] at dv
    have hit := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr dv
    have := Nat.le_of_dvd (by omega : 0<s-2) hit
    omega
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
  rw [center] at dx
  rcases pr.dvd_mul.mp dx with d|d
  · exact eq ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow d))
  exact nq (((Nat.prime_dvd_prime_iff_eq pr hq).mp d) ▸ dr)

end Excess

theorem match_two_primes {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p≤(y+1).factorization p) :
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^22*s<q ∧ y+1=(x+1)*p^j := by
  have me := selected_cofactor_one lt same div high hp hq ep shape sel
  refine ⟨me,?_⟩
  rw [me,pow_one] at shape
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have small := selected_size lt same div hp (show p^e∣x+1 from ⟨q,shape⟩) sel
  have upper := (Excess.heights lt same div (by omega) gap).2.1
  have far := Excess.separated high shape small upper
  obtain ⟨V,v⟩ := div 1 (by decide)
  have pow := Excess.pure same hp hq shape v (by omega) (Excess.form lt v (by omega) gap) (by omega)
  exact ⟨s,V.factorization p,lo,gap,far,v.trans (congrArg ((x+1)*·) pow)⟩

#print axioms match_two_primes
end ErdosWoods.Three
