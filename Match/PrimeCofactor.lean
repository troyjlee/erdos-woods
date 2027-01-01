import Match.PrimeNeutral
import Match.SharedSupport

/-!
# A simple larger prime from the 40-bit cutoff

If the other prime power were repeated, its prime would either be
absent from the quotient or reach exponent three. The first case
leaves a prime-power quotient, the second shares the entire support.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.PrimeGap
open Benelux
variable {x y p q e m j : ℕ}

theorem exponent_one (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j)
    (shape : x+1=p^e*q^m) (cert : p<2900 → SmallGap.clear p=true) : m=1 := by
  obtain ⟨r,hr,ne,one,_⟩ := neutral lt same div hp v cert
  have d := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
  rw [shape] at d
  rcases hr.dvd_mul.mp d with a|b
  · exact False.elim (ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow a)))
  have mp : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at b
    exact hr.not_dvd_one b
  have pay : r^m∣x+1 := by
    rw [shape]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow b) m) _
  have := (hr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp pay
  omega

theorem one_of_selected (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^40≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p≤(y+1).factorization p)
    (cert : p<2900 → SmallGap.clear p=true) : m=1 := by
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (by omega : 0<(x+1)*V)
  have pd : p∣V := by
    have dx := (dvd_pow_self p ep.ne').trans (show p^e∣x+1 from ⟨q^m,shape⟩)
    have pos := hp.factorization_pos_of_dvd (by omega : x+1≠0) dx
    rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at sel
    exact Nat.dvd_of_factorization_pos (by omega : V.factorization p≠0)
  have cover (r : ℕ) (hr : r.Prime) (d : r∣x+1) : r=p ∨ r=q := by
    rw [shape] at d
    rcases hr.dvd_mul.mp d with a|b
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow a))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow b))
  by_cases qd : q∣V
  · by_contra ne
    have shared (r : ℕ) (hr : r.Prime) (d : r∣x+1) : r∣V := by
      rcases cover r hr d with rfl|rfl <;> assumption
    apply large.not_gt
    apply match_shared_triples lt same div v shared
    intro r hr dr
    have hit := Nat.dvd_of_mem_primeFactors
      ((same 1 (by decide)).symm.subset (hr.mem_primeFactors dr (by omega)))
    have pos := hr.factorization_pos_of_dvd (by omega : x+1≠0) hit
    rcases cover r hr hit with rfl|rfl
    · omega
    have mm : m=0 ∨ 2≤m := by omega
    rcases mm with h|h
    · rw [shape,h,pow_zero,mul_one] at hit
      have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hit)
      subst r
      omega
    have two := (hr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp
      (show r^2∣x+1 by rw [shape];exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ h) _)
    have up := hr.factorization_pos_of_dvd vp.ne' qd
    rw [v,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply]
    omega
  have only {r : ℕ} (hr : r.Prime) (dr : r∣V) : r=p := by
    have dy : r∣y+1 := by rw [v];exact dvd_mul_of_dvd_right dr _
    have dx := Nat.dvd_of_mem_primeFactors
      ((same 1 (by decide)).symm.subset (hr.mem_primeFactors dy (by omega)))
    exact (cover _ hr dx).resolve_right (fun h => qd (h ▸ dr))
  rw [Nat.eq_prime_pow_of_unique_prime_dvd vp.ne' only] at v
  exact exponent_one lt same div hp v shape cert

theorem ordered (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^40≤x+1) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (shape : x+1=p^e*q^m) (orient : p≤q)
    (cert : ∀ r : ℕ, r.Prime → r<2900 → SmallGap.clear r=true) :
    m=1 ∧ p^e<q ∧ 10*(x+1).factorization p≤(y+1).factorization p ∧
    (x+1)^4<2^59*q^5 ∧ 2^20<q := by
  have lesser {a b i k : ℕ} (pr : a.Prime) (h : x+1=a^i*b^k)
      (sel : 10*(x+1).factorization a≤(y+1).factorization a) : a^i<b^k := by
    have sm := (Nat.pow_le_pow_left (PowerSpacing.selected_part pr h sel) 5).trans_lt
      (match_high_upper lt same div).2
    by_contra! le
    have sqr : x+1≤(a^i)^2 := by rw [h,sq];exact Nat.mul_le_mul_left _ le
    have z : (x+1)^5 < (2^59*(x+1))^2 := by
      apply (Nat.pow_le_pow_left sqr 5).trans_lt
      rw [←pow_mul,mul_comm 2 5,pow_mul]
      exact Nat.pow_lt_pow_left sm (by decide)
    rw [mul_pow,←pow_mul] at z
    have : 2^118≤(x+1)^3 := (by decide : (2:ℕ)^118≤(2^40)^3).trans
      (Nat.pow_le_pow_left large _)
    exact z.not_ge (by
      rw [show (x+1)^5=(x+1)^3*(x+1)^2 by ring]
      exact Nat.mul_le_mul_right _ this)
  obtain ⟨r,hr,d,sel⟩ := match_ratio_at_least_ten lt same div
  rw [shape] at d
  rcases hr.dvd_mul.mp d with a|b
  · have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow a)
    subst r
    have one := one_of_selected lt same div large hp hq ep shape sel (cert p hp)
    have ord := lesser hp shape sel
    have sm := (Nat.pow_le_pow_left (PowerSpacing.selected_part hp shape sel) 5).trans_lt
      (match_high_upper lt same div).2
    rw [one,pow_one] at shape ord
    have ratio : (x+1)^4<2^59*q^5 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=x+1)
      calc
        _ = (p^e)^5*q^5 := by rw [shape];ring
        _ < 2^59*(x+1)*q^5 := Nat.mul_lt_mul_of_pos_right sm (Nat.pow_pos hq.pos)
        _ = _ := by ring
    refine ⟨one,ord,sel,ratio,?_⟩
    by_contra! le
    have low := Nat.pow_le_pow_left large 4
    have up := Nat.pow_le_pow_left le 5
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow b)
  subst r
  have rev := shape.trans (mul_comm _ _)
  have one := one_of_selected lt same div large hq hp mp rev sel (cert q hq)
  have ord := lesser hq rev sel
  rw [one,pow_one] at ord
  exact False.elim (ord.not_ge (orient.trans (Nat.le_self_pow mp.ne' _)))

end ErdosWoods.Three.PrimeGap
