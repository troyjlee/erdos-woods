import Match.TwoResidue

/-!
# Necessary conditions for a center supported on two primes

The endpoint divisibilities give a congruence modulo the full product of the
two odd neighbors. The tenfold-growth witness selects one of the two primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ErdosWoods.Three
open Benelux Benelux.Shared

private theorem split_quotient {V r : ℕ} (vp : 0<V)
    (supp : ∀ n : ℕ, n.Prime → n∣V → n=2 ∨ n=r) :
    ∃ a b : ℕ, V=2^a*r^b := by
  have cd := Nat.coprime_ordCompl Nat.prime_two vp.ne'
  have cp := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd V 2) vp
  have only {n : ℕ} (hn : n.Prime) (dn : n ∣ V/2^V.factorization 2) : n=r := by
    rcases supp n hn (dn.trans (Nat.ordCompl_dvd V 2)) with rfl|e
    · exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp cd) dn)
    exact e
  exact ⟨V.factorization 2,_,(Nat.ordProj_mul_ordCompl_eq_self V 2).symm.trans
    (congrArg (fun z => 2^V.factorization 2*z) (Nat.eq_prime_pow_of_unique_prime_dvd cp.ne' only))⟩

theorem adjacent_necessary {x y r u w : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hr : r.Prime) (up : 0<u) (sh : x+1=2^u*r^w)
    (rne : r≠2) (wp : 0<w) :
    ∃ a b : ℕ, y+1=(x+1)*(2^a*r^b) ∧ (2^a*r^b)^5 < 2^147*(x+1)^13 ∧
      (x+1)^2 ≤ 2^a*r^b ∧ 2^a*r^b ≡ 1 [MOD (x+1)^2-1] ∧ 1000≤x ∧
      (9*u≤a ∨ 9*w≤b) := by
  have two : 2∣x+1 := by rw [sh];exact dvd_mul_of_dvd_left (dvd_pow_self _ up.ne') _
  have dr : r∣x+1 := by rw [sh];exact dvd_mul_of_dvd_right (dvd_pow_self _ wp.ne') _
  have hx : 0<x := by
    have := hr.one_lt.trans_le (Nat.le_of_dvd (by omega) dr)
    omega
  have support (q : ℕ) (hq : q.Prime) (d : q∣x+1) : q=2 ∨ q=r := by
    rw [sh] at d
    rcases hq.dvd_mul.mp d with dp|dq
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow dp))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow dq))
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have supp (q : ℕ) (hq : q.Prime) (d : q∣V) : q=2 ∨ q=r := by
    have dy : q∣y+1 := by rw [v];exact dvd_mul_of_dvd_right d _
    exact support q hq (Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hq.mem_primeFactors dy (by omega))))
  obtain ⟨a,b,rfl⟩ := split_quotient vp supp
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have form := Excess.form lt v (by omega) gap
  have square := Excess.square_le (by omega) (by omega) form
  have bound := match_power same
  rw [v,mul_pow,show 2^147*(x+1)^18=(x+1)^5*(2^147*(x+1)^13) by ring] at bound
  refine ⟨a,b,v,Nat.lt_of_mul_lt_mul_left bound,square,?_,
    dividing_start hx lt same (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide)),?_⟩
  · have co : Nat.Coprime ((x+1)^2-1) 2 :=
      ((Nat.coprime_self_sub_left (show 1≤(x+1)^2 from Nat.pow_pos (by omega))).mpr
        (Nat.coprime_one_left _)).of_dvd_right (two.trans (dvd_pow_self _ (by decide)))
    apply Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one
    have z : 2*(2^a*r^b)=s*((x+1)^2-1)+2 := by rw [Nat.mul_sub,mul_one];omega
    rw [z,mul_one,mul_comm s]
    exact Nat.ModEq.modulus_mul_add
  obtain ⟨p,hp,dp,sel⟩ := match_ratio_at_least_ten lt same div
  rw [v,Nat.factorization_mul (by omega) vp.ne',sh,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hr.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hr.ne_zero),
    Nat.prime_two.factorization_pow,hr.factorization_pow,
    Nat.prime_two.factorization_pow,hr.factorization_pow] at sel
  rcases support p hp dp with rfl|rfl <;>
    simp [rne,Ne.symm rne] at sel <;> omega

#print axioms adjacent_necessary
end ErdosWoods.Three
