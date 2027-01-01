import Match.RepeatedCofactorObstruction
import Match.OrbitCyclotomic
import Match.TwoPeriods

/-! # Two-prime centers ordered by the primes themselves -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1300
namespace ErdosWoods.Three
open Benelux Benelux.Concentration

theorem match_two_structure {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^58≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q) :
    p^e≤q^m ∧ 2^23<q ∧ 10*(x+1).factorization p≤(y+1).factorization p ∧
    (∃ j : ℕ, y+1=(x+1)*p^j) ∧
    (m=1 ∨ (m=2 ∧ x+1<2^200 ∧ p^e<2^11)) := by
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have ord : p^e≤q^m := by
    by_contra! h
    have le := Nat.le_self_pow mp.ne' q
    have ne : e≠1 := by intro one;rw [one,pow_one] at h;omega
    obtain ⟨_,_,small,_,big⟩ := match_two_repeated lt same div high hq hp mp
      (shape.trans (mul_comm _ _)) h.le ne gap
    omega
  obtain ⟨sel,_,v⟩ := match_two_pure lt same div high hp hq ep shape ord
  by_cases one : m=1
  · refine ⟨ord,?_,sel,v,.inl one⟩
    have part := PowerSpacing.selected_part hp shape sel
    have small := (Nat.pow_le_pow_left part 5).trans_lt (match_high_upper lt same div).2
    rw [one,pow_one] at shape
    by_contra! bad
    have z : (x+1)^5 < 2^174*(x+1) := by
      calc
        _ = (p^e)^5*q^5 := by rw [shape,mul_pow]
        _ < (2^59*(x+1))*(2^23)^5 := Nat.mul_lt_mul_of_lt_of_le
          small (Nat.pow_le_pow_left bad _) (by decide)
        _ = _ := by ring
    apply z.not_ge
    calc
      _ ≤ (x+1)^4*(x+1) := Nat.mul_le_mul_right _
        ((by decide : (2:ℕ)^174≤(2^58)^4).trans (Nat.pow_le_pow_left high _))
      _ = _ := by ring
  obtain ⟨two,bound,low,_,far⟩ := match_two_repeated lt same div high hp hq ep shape ord one gap
  exact ⟨ord,far,sel,v,.inr ⟨two,bound,low⟩⟩

theorem match_two_order_200 {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^200≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q) :
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^48*s<q ∧ y+1=(x+1)*p^j ∧ 2*j∣Nat.gcd x.totient (x+2).totient ∧
      ∀ k : ℕ, 0<k → p^(2*k) ≡ 1 [MOD q] →
        j<k ∧ q≤(s-2)*p^(k-j)+2 ∧ (x+1)^2*q<2*p^k := by
  obtain ⟨ord,_,sel,⟨j,v⟩,_⟩ := match_two_structure lt same div (by omega) hp hq ep mp shape orient
  have one := match_two_one_200 lt same div high hp hq ep shape ord
  have sep := match_two_separation lt same div (by omega) hp hq ep shape ord
  have pq : p≠q := by have := Nat.le_self_pow ep.ne' p;omega
  have part := PowerSpacing.selected_part hp shape sel
  rw [one,pow_one] at shape
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have joint := (match_multiplier_ninth lt same div gap (by omega)).1
  have far : 2^48*s<q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^e)
    rw [←shape]
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    calc
      _ = 2^240*(s*p^e)^5 := by ring
      _ < 2^240*(2^158*(x+1)^3) := Nat.mul_lt_mul_of_pos_left
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left s part) 5).trans_lt joint) (by decide)
      _ = 2^398*(x+1)^3 := by ring
      _ ≤ (x+1)^2*(x+1)^3 := Nat.mul_le_mul_right _
        ((by decide : (2:ℕ)^398≤(2^200)^2).trans (Nat.pow_le_pow_left high _))
      _ = _ := by ring
  exact ⟨one,s,j,lo,gap,far,v,match_orbit_totient lt same div (by omega) v,
    fun k kp per => neutral_period lt same div hp hq pq shape (by omega) gap (by omega) v kp per⟩

#print axioms match_two_structure
#print axioms match_two_order_200
end ErdosWoods.Three
