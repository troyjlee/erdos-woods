import Three.BeneluxConcentratedOrderSplit

/-!
# Removing an odd prime power from an exponent of two

Suppose V = 2^(m*q^a), with q an odd prime. If 2^m−1 is prime, at
least one endpoint has no prime in common with it. At this endpoint
both the smaller and larger entries are 1 modulo q. Unless q is itself
the Mersenne prime, this forces the smaller centre to vanish modulo q,
and hence forces q to divide 2^m. In the exceptional case the two
endpoint residues force q = 3 and m = 2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

open private divisor_one order_or_congruent prod_one from Three.BeneluxConcentratedOrder
open private old_factors from Three.BeneluxConcentratedOrderSplit

private theorem no_old_prime {x y w q a : ℕ} (hx : 0<x) (hy : 0<y)
    (same : x.primeFactors=y.primeFactors) (hw : 1<w) (pq : q.Prime)
    (per : w^(q^a) ≡ 1 [MOD x]) (cop : x.Coprime (w-1)) :
    x ≡ 1 [MOD q] ∧ y ≡ 1 [MOD q] := by
  refine ⟨divisor_one hx hw.le pq cop per, prod_one hy ?_⟩
  intro r pr ry
  have rx := Nat.dvd_of_mem_primeFactors (same.symm.subset (pr.mem_primeFactors ry hy.ne'))
  rcases order_or_congruent pr pq (per.of_dvd rx) with old|ok
  · exact False.elim (pr.not_dvd_one (cop.gcd_eq_one ▸
      Nat.dvd_gcd rx ((Nat.modEq_iff_dvd' hw.le).mp old.symm)))
  exact ok

/-- If w−1 is prime, an odd prime-power exponent q^a at base w
requires either q∣w or the exceptional coincidence w=4, q=3. -/
theorem prime_predecessor {x y w q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*w^(q^a))
    (old : (w-1).Prime) (hq : q.Prime) (oddq : Odd q) :
    q ∣ w ∨ (w=4 ∧ q=3) := by
  have lo := old.two_le
  have hw : 1<w := by omega
  have q3 : 3≤q := by have := hq.two_le; rw [Nat.odd_iff] at oddq; omega
  obtain ⟨per₁,per₂⟩ := quotient_orders l r form
  by_cases o2 : w-1=2
  · left
    by_cases ev : 2∣x+1
    · exact False.elim (no_dyadic_order (b:=1) hx l r form (by omega) hq oddq ev)
    have odd : Odd (x+1) := Nat.odd_iff.mpr (by omega)
    have h := odd_quotient_residue hx lt same l r form
      (by rw [show w=3 by omega];decide) oddq.pow odd
    omega
  have side : (x ≡ 1 [MOD q] ∧ y ≡ 1 [MOD q]) ∨
      (x+2 ≡ 1 [MOD q] ∧ y+2 ≡ 1 [MOD q]) := by
    by_cases d : w-1 ∣ x
    · have n : ¬w-1 ∣ x+2 := by
        intro b
        have p2 : w-1∣2 := (Nat.dvd_add_iff_right d).mpr b
        exact o2 ((Nat.prime_dvd_prime_iff_eq old Nat.prime_two).mp p2)
      exact .inr (no_old_prime (by omega) (by omega) (same 2 (by decide)) hw hq per₂
        (old.coprime_iff_not_dvd.mpr n).symm)
    exact .inl (no_old_prime hx (hx.trans lt) (same 0 (by decide)) hw hq per₁
      (old.coprime_iff_not_dvd.mpr d).symm)
  by_cases hit : q ∣ w-1
  · right
    have eq := (Nat.prime_dvd_prime_iff_eq hq old).mp hit
    have fresh (n : ℕ) (pn : 0<n) (per : w^(q^a) ≡ 1 [MOD n]) :
        n ≡ 0 [MOD q] ∨ n ≡ 1 [MOD q] := by
      by_cases d : q ∣ n
      · exact .inl (Nat.modEq_zero_iff_dvd.mpr d)
      exact .inr (divisor_one pn hw.le hq
        (old.coprime_iff_not_dvd.mpr (by rwa [←eq])).symm per)
    have e := fresh _ hx per₁
    have f := fresh _ (by omega : 0<x+2) per₂
    have cut : q=3 := by
      by_contra ne
      rcases e with e|e <;> rcases f with f|f <;>
        have := ((e.add_right 2).symm.trans f).eq_of_lt_of_lt (by omega) (by omega) <;>
        contradiction
    omega
  left
  have aligned : y ≡ x [MOD q] := by
    rcases side with h|h
    · exact h.2.trans h.1.symm
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) (h.2.trans h.1.symm)
  have dx : q ∣ x+1 := by
    by_contra bad
    have e := aligned.add_right 1
    rw [form] at e
    have one : w^(q^a) ≡ 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime
      (hq.coprime_iff_not_dvd.mpr bad).gcd_eq_one (by simpa only [mul_one] using e)
    rcases order_or_congruent hq hq one with h|h
    · exact hit ((Nat.modEq_iff_dvd' hw.le).mp h.symm)
    rw [Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt hq.one_lt] at h
    contradiction
  obtain ⟨d,_,dw,_,res,_⟩ := old_factors hw hq hit hx per₁
  have dq := ((res.add_right 1).dvd_iff (dvd_refl q)).mp dx
  rcases (Nat.dvd_prime old).mp dw with one|u
  · exact False.elim ((Nat.le_of_dvd (by omega : 0<d+1) dq).not_gt (by omega))
  rwa [show d+1=w by omega] at dq

/-- The exponent left after removing any odd prime power from the
exponent of a dyadic quotient is not a Mersenne-prime index, except
possibly for index 2 when the removed power is a power of 3. -/
theorem mersenne_order {x y m q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*2^(m*q^a))
    (old : (2^m-1).Prime) (hq : q.Prime) (oddq : Odd q) :
    m=2 ∧ q=3 := by
  rw [pow_mul] at form
  rcases prime_predecessor hx lt same l r form old hq oddq with hit|⟨eq,e⟩
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hit)
    rw [Nat.odd_iff] at oddq
    omega
  exact ⟨Nat.pow_right_injective (a:=2) le_rfl (show 2^m=2^2 from eq),e⟩

private theorem prime_if_one_factor {d m j : ℕ} (pd : d.Prime) (hm : 2≤m)
    (eq : 2^m-1 = d^j) : (2^m-1).Prime := by
  have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hm
  have four : 4∣(2:ℕ)^m := pow_dvd_pow _ hm
  have jp : 0<j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at eq
    omega
  have dv : d∣2^m-1 := by rw [eq];exact dvd_pow_self _ jp.ne'
  have odd : d%2=1 := pd.eq_two_or_odd.resolve_left (by rintro rfl;omega)
  have sq : d^2 ≡ 1 [MOD 2*(d+1)] := by
    have double : 2∣d-1 := by omega
    have eq' : d^2-1=(d-1)*(d+1) := by
      have h := pd.one_lt
      have t : d-1+1=d := by omega
      have u : d^2-1+1=d^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ pd.pos)
      nlinarith only [u,congrArg (fun z => z*(d+1)) t]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pd.pos)).mpr
    rw [eq']
    exact Nat.mul_dvd_mul double (dvd_refl _)
  have zj : d^j+1=2^m := by omega
  rcases Nat.even_or_odd j with ⟨u,ju⟩|⟨u,ju⟩
  · have b := sq.pow u
    rw [←pow_mul,two_mul u,←ju,one_pow] at b
    have t := b.of_dvd (show 4∣2*(d+1) from Nat.mul_dvd_mul_left _ (by omega : 2∣d+1))
    rw [Nat.ModEq] at t
    omega
  have b := (sq.pow u).mul_right d
  rw [←pow_mul,←pow_succ,←ju,one_pow,one_mul] at b
  have t := b.add_right 1
  rw [zj] at t
  have pp := (t.dvd_iff (show d+1∣2*(d+1) from dvd_mul_left _ _)).mpr (dvd_refl _)
  obtain ⟨n,le,dn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp pp
  have mn : m=n := by
    by_contra fail
    have div : 2*(d+1)∣2^m := by
      rw [dn,mul_comm,←pow_succ]
      exact pow_dvd_pow _ (by omega)
    have bad := (t.dvd_iff (dvd_refl _)).mp div
    have := Nat.le_of_dvd (by omega : 0<d+1) bad
    omega
  rw [←mn] at dn
  rw [←dn,Nat.add_sub_cancel]
  exact pd

/-- Unless m=2 and q=3, the remaining Mersenne number has
at least two distinct prime factors. -/
theorem mersenne_factors {x y m q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*2^(m*q^a))
    (hq : q.Prime) (oddq : Odd q) :
    (m=2 ∧ q=3) ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u≠v ∧ u∣2^m-1 ∧ v∣2^m-1 := by
  have hm : 2≤m := by
    by_contra! bad
    interval_cases m
    · simp at form
      omega
    rw [one_mul] at form
    exact no_small_prime_power_quotient hx lt same l r form Nat.prime_two (by decide) hq oddq
  have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hm
  obtain ⟨u,pu,du⟩ := Nat.exists_prime_and_dvd (show 2^m-1≠1 by omega)
  by_cases ex : ∃ v : ℕ, v.Prime ∧ u≠v ∧ v∣2^m-1
  · obtain ⟨v,pv,ne,dv⟩ := ex
    exact .inr ⟨u,v,pu,pv,ne,du,dv⟩
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (show 2^m-1≠0 by omega)
    (p:=u) (fun {d} pd dd => by
      by_contra ne
      exact ex ⟨d,pd,Ne.symm ne,dd⟩)
  exact .inl (mersenne_order hx lt same l r form (prime_if_one_factor pu hm eq) hq oddq)

#print axioms mersenne_factors
#print axioms prime_predecessor
#print axioms mersenne_order
end ErdosWoods.Three.Benelux.Shared
