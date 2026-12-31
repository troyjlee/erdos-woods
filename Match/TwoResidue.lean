import Match.TwoPrimes

/-!
# The smaller prime power is forced, and signed residues of the other factor

A large two-prime center has a single prime supporting the whole quotient.
We may use every power of that prime up to the square of the cofactor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three
open Benelux Benelux.Concentration
open private selected_size from Match.ConcentrationPowers

namespace Excess

private theorem too_small {X L : ℕ} (high : 2^324≤X)
    (small : L^5<2^59*X) (bound : X≤L^3) : False := by
  have xp : 0<X := by omega
  have z : X^5 < 2^177*X^3 := by
    calc
      _ ≤ (L^3)^5 := Nat.pow_le_pow_left bound _
      _ = (L^5)^3 := by ring
      _ < (2^59*X)^3 := Nat.pow_lt_pow_left small (by decide)
      _ = _ := by ring
  rw [show X^5=X^2*X^3 by ring] at z
  have le := Nat.lt_of_mul_lt_mul_right z
  have lower : 2^177≤X^2 := (show 2^177≤X by omega).trans (Nat.le_self_pow (by decide) _)
  exact le.not_ge lower

theorem selected {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (hq : q.Prime) (mp : 0<m) (shape : x+1=p^e*q^m)
    (bound : p≤(q^m)^2) : 10*(x+1).factorization p≤(y+1).factorization p := by
  obtain ⟨t,ht,d,sel⟩ := match_ratio_at_least_ten lt same div
  rw [shape] at d
  rcases ht.dvd_mul.mp d with a|a
  · rwa [←(Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow a)]
  have tq := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow a)
  subst t
  have one := selected_cofactor_one lt same div high hq hp mp (shape.trans (mul_comm _ _)) sel
  have small := selected_size lt same div hq (show q^m∣x+1 by rw [shape];exact dvd_mul_left _ _) sel
  apply False.elim (too_small high small ?_)
  rw [shape,one,pow_one,show (q^m)^3=(q^m)^2*q^m by ring]
  exact Nat.mul_le_mul_right _ bound

theorem square_le {s V X : ℕ} (lo : 2≤s) (xp : 0<X) (g : 2*V+(s-2)=s*X^2) :
    X^2≤V := by
  have a := Nat.mul_le_mul_right (X^2) lo
  have z := Nat.le_mul_of_pos_right (s-2) (Nat.pow_pos (n:=2) xp)
  rw [Nat.sub_mul] at z
  omega

end Excess

theorem match_two_residue {x y p e q m k A b : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m) (kp : 0<k)
    (shape : x+1=p^e*q^m) (size : p^k≤(q^m)^2)
    (bp : 0<b) (bs : b≤(p^e)^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*(↑(q^m):ℤ)^2 ≡ a [ZMOD ↑(p^k)]) :
    m=1 ∧ 2^22*p^k<q^m*A ∧ (p^k)^5<2^155*(x+1)^3*A^5 := by
  have sel := Excess.selected lt same div high hp hq mp shape
    ((Nat.le_self_pow kp.ne' p).trans size)
  obtain ⟨one,s,j,lo,gap,sep,v⟩ := match_two_primes lt same div high hp hq ep shape sel
  have g := Excess.form lt v (by omega) gap
  have lim := Excess.square_le (by omega) (by omega) g
  have dvd : (p^e)^2*p^k∣p^j := by
    have le := (Nat.mul_le_mul_left ((p^e)^2) size).trans
      (by rwa [←mul_pow,←shape] : (p^e)^2*(q^m)^2≤p^j)
    rw [←pow_mul,←pow_add] at le ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)
  have close := cofactor_bound (by omega) g shape dvd bp bs left right rel
  refine ⟨one,?_,?_⟩
  · calc
      _ < 2^22*(s*A) := Nat.mul_lt_mul_of_pos_left close (by decide)
      _ = 2^22*s*A := by rw [mul_assoc]
      _ ≤ q^m*A := Nat.mul_le_mul_right _ (by rw [one,pow_one];exact sep.le)
  have upper := (Excess.heights lt same div (by omega) gap).2.1
  exact (Nat.pow_lt_pow_left close (by decide : 5≠0)).trans_le
    (by rw [mul_pow];exact Nat.mul_le_mul_right _ upper.le)

#print axioms match_two_residue
end ErdosWoods.Three
