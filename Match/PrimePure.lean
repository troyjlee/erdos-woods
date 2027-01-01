import Match.RepeatedGap

/-! # The larger prime of a two-prime center does not divide the quotient -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.PrimeGap
open Benelux

theorem pure {x y p q e m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^40≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q)
    (cert : ∀ r : ℕ, r.Prime → r<2900 → SmallGap.clear r=true) :
    m=1 ∧ p^e<q ∧ (x+1)^4<2^59*q^5 ∧ 2^20<q ∧ ∃ j : ℕ, y+1=(x+1)*p^j := by
  obtain ⟨one,sep,sel,ratio,big⟩ := ordered lt same div high hp hq ep mp shape orient cert
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (by omega : 0<(x+1)*V)
  have dp : p∣V := by
    have dx := (dvd_pow_self p ep.ne').trans (show p^e∣x+1 from ⟨q^m,shape⟩)
    have pos := hp.factorization_pos_of_dvd (by omega : x+1≠0) dx
    rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at sel
    exact Nat.dvd_of_factorization_pos (by omega : V.factorization p≠0)
  let P := highPart (x+1) (y+1)
  have pay : p^e≤P := PowerSpacing.selected_part hp shape sel
  rw [one,pow_one] at shape
  have cover (r : ℕ) (hr : r.Prime) (dr : r∣y+1) : r=p ∨ r=q := by
    have d := Nat.dvd_of_mem_primeFactors
      ((same 1 (by decide)).symm.subset (hr.mem_primeFactors dr (by omega)))
    rw [shape] at d
    rcases hr.dvd_mul.mp d with a|b
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow a))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp b)
  have miss : ¬q∣V := by
    intro hit
    obtain ⟨s,lo,gap,sqpay,_⟩ := high_data lt same div
    have rep (r : ℕ) (hr : r.Prime) (dr : r∣y+1) : 2≤(y+1).factorization r := by
      have h := Nat.dvd_of_mem_primeFactors
        ((same 1 (by decide)).symm.subset (hr.mem_primeFactors dr (by omega)))
      have h' : r∣V := by rcases cover r hr dr with rfl|rfl <;> assumption
      have := hr.factorization_pos_of_dvd (by omega : x+1≠0) h
      have := hr.factorization_pos_of_dvd vp.ne' h'
      rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply]
      omega
    have upper := match_repeated_gap lt same div gap high rep
    have qx : q∣x+1 := ⟨_,shape.trans (mul_comm _ _)⟩
    have qs : q∣s-2 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hit 2)).mpr
      rw [Excess.form lt v (by omega) gap]
      exact dvd_mul_of_dvd_right (qx.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have small : P<q := by
      by_contra! large
      have cost : P^5<2^59*(x+1) := (match_high_upper lt same div).2
      have low : q^5<2^59*q^2 := (Nat.pow_le_pow_left large _).trans_lt
        (cost.trans_le (Nat.mul_le_mul_left _ (by rw [shape,sq q];exact Nat.mul_le_mul_right _ sep.le)))
      have power : 2^59≤q^3 := (by decide : (2:ℕ)^59≤(2^20)^3).trans
        (Nat.pow_le_pow_left big.le 3)
      exact low.not_ge (by rw [show q^5=q^3*q^2 by ring];exact Nat.mul_le_mul_right _ power)
    have cop := hq.coprime_iff_not_dvd.mpr
      (fun d => small.not_ge (Nat.le_of_dvd (highPart_pos _ _) d))
    have d : P^2*q∣s-2 := (cop.symm.pow_left 2).mul_dvd_of_dvd_of_dvd sqpay qs
    apply upper.not_ge
    calc
      _ = 3*p^e*q := by rw [shape,mul_assoc]
      _ ≤ P^2*q := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (match_high_split lt same div).1 pay)
      _ ≤ s-2 := Nat.le_of_dvd (by omega) d
      _ ≤ s := Nat.sub_le _ _
  have only {r : ℕ} (hr : r.Prime) (dr : r∣V) : r=p := by
    have dy : r∣y+1 := by rw [v];exact dvd_mul_of_dvd_right dr _
    exact (cover _ hr dy).resolve_right (fun h => miss (h ▸ dr))
  rw [Nat.eq_prime_pow_of_unique_prime_dvd vp.ne' only] at v
  exact ⟨one,sep,ratio,big,_,v⟩

end ErdosWoods.Three.PrimeGap
