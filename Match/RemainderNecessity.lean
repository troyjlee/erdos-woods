import Match.PowerRemainder
import Match.RemainderTest

/-! # The remainder test applies to every two-prime center -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1800
namespace ErdosWoods.Three
open Benelux Benelux.Shared
namespace PowerRemainder

private theorem split_quotient {V p r : ℕ} (hp : p.Prime) (vp : 0<V)
    (supp : ∀ n : ℕ, n.Prime → n∣V → n=p ∨ n=r) :
    ∃ a b : ℕ, V=p^a*r^b := by
  have cd := Nat.coprime_ordCompl hp vp.ne'
  have cp := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd V p) vp
  have only {n : ℕ} (hn : n.Prime) (dn : n ∣ V/p^V.factorization p) : n=r := by
    rcases supp n hn (dn.trans (Nat.ordCompl_dvd V p)) with rfl|e
    · exact False.elim ((hp.coprime_iff_not_dvd.mp cd) dn)
    exact e
  exact ⟨V.factorization p,_,(Nat.ordProj_mul_ordCompl_eq_self V p).symm.trans
    (congrArg (fun z => p^V.factorization p*z) (Nat.eq_prime_pow_of_unique_prime_dvd cp.ne' only))⟩

private theorem data {x y p r u w : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hr : r.Prime)
    (sh : x+1=p^u*r^w) (rne : r≠p) (wp : 0<w) :
    ∃ a b : ℕ, (p^a*r^b)^5 < 2^147*(x+1)^13 ∧
      2*(p^a*r^b) ≡ 2 [MOD (x+1)^2-1] ∧ 1000<x+1 ∧
      (9*u≤a ∨ 9*w≤b) := by
  have dr : r∣x+1 := by rw [sh];exact dvd_mul_of_dvd_right (dvd_pow_self _ wp.ne') _
  have hx : 0<x := by
    have := hr.one_lt.trans_le (Nat.le_of_dvd (by omega) dr)
    omega
  have support (q : ℕ) (hq : q.Prime) (d : q∣x+1) : q=p ∨ q=r := by
    rw [sh] at d
    rcases hq.dvd_mul.mp d with dp|dq
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow dp))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow dq))
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have supp (q : ℕ) (hq : q.Prime) (d : q∣V) : q=p ∨ q=r := by
    have dy : q∣y+1 := by rw [v];exact dvd_mul_of_dvd_right d _
    exact support q hq (Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hq.mem_primeFactors dy (by omega))))
  obtain ⟨a,b,rfl⟩ := split_quotient hp vp supp
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have form := Excess.form lt v (by omega) gap
  have bound := match_power same
  rw [v,mul_pow,show 2^147*(x+1)^18=(x+1)^5*(2^147*(x+1)^13) by ring] at bound
  have st := dividing_start hx lt same (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  refine ⟨a,b,Nat.lt_of_mul_lt_mul_left bound,?_,by omega,?_⟩
  · have z : 2*(p^a*r^b)=s*((x+1)^2-1)+2 := by rw [Nat.mul_sub,mul_one];omega
    rw [z,mul_comm s]
    exact Nat.ModEq.modulus_mul_add
  obtain ⟨q,hq,dp,sel⟩ := match_ratio_at_least_ten lt same div
  rw [v,Nat.factorization_mul (by omega) vp.ne',sh,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero),
    hp.factorization_pow,hr.factorization_pow,
    hp.factorization_pow,hr.factorization_pow] at sel
  rcases support q hq dp with rfl|rfl <;>
    simp [rne,Ne.symm rne] at sel <;> omega

def hit (X P : ℕ) : Prop :=
  P^45<2^147*X^13 ∧ ∃ i : ℕ, 3 ≤ i ∧ P^(5*(i+1))<2^147*X^13 ∧
    (2*P^i%(X^2-1))∣2*X^2

end PowerRemainder
open PowerRemainder

theorem match_remainder {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (ep : 0<e) (mp : 0<m) (shape : x+1=p^e*q^m) :
    1000<x+1 ∧ (hit (x+1) (p^e) ∨ hit (x+1) (q^m)) := by
  obtain ⟨a,b,height,per,st,jump⟩ := data lt same div hp hq shape ne.symm mp
  refine ⟨st,?_⟩
  rcases jump with l|r
  · exact .inl (index hp.two_le hq.two_le ep mp shape st l height per)
  rw [mul_comm (p^a)] at height per
  exact .inr (index hq.two_le hp.two_le mp ep (shape.trans (mul_comm _ _)) st r height per)

#print axioms match_remainder
end ErdosWoods.Three
