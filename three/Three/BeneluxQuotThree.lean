import Three.BeneluxQuotSplit

/-!
# Three prime factors in the endpoint multiplier

The endpoint quotients U and W are both 1 modulo s. If s+1 had only
two distinct prime factors, coprimality would force U and W to be
powers of those primes separately. Their exponents would have gcd at
least four by the period argument, but at most three by spacing.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Shared

private theorem period_of_column {s m U : ℕ} (h : 2*U=2+m*(m+1)*s) :
    U ≡ 1 [MOD s] := by
  have even : 2 ∣ m*(m+1) := by
    rcases (show 2 ∣ m ∨ 2 ∣ m+1 by omega) with a|a
    · exact dvd_mul_of_dvd_left a _
    exact dvd_mul_of_dvd_right a _
  obtain ⟨z,hz⟩ := even
  rw [hz] at h
  have e : U=1+s*z := by linarith only [h]
  rw [e]
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ 1+s*z by omega)).mpr (by simp)).symm

private theorem period_power {s p k : ℕ} (a : ℕ) (h : p^k ≡ 1 [MOD s]) : (p^a)^k ≡ 1 [MOD s] := by
  have v := h.pow a
  rwa [Nat.pow_right_comm,one_pow] at v

/-- Matching supports and endpoint divisibility force at least three distinct
primes in s+1. The center is used only for its matching support. -/
theorem multiplier_three {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    3 ≤ (s+1).primeFactors.card := by
  by_contra! few
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  obtain ⟨q,hq,dw⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  have dis (d : ℕ) (pr : d.Prime) (a : d ∣ U) (b : d ∣ W) : False := by
    have t := Nat.dvd_gcd a b
    rw [cp.gcd_eq_one] at t
    exact pr.ne_one (Nat.eq_one_of_dvd_one t)
  have ne : p ≠ q := by rintro e; exact dis p hp du (e.symm ▸ dw)
  have ps := (support p hp (dvd_mul_of_dvd_left du W)).1
  have qs := (support q hq (dvd_mul_of_dvd_right dw U)).1
  have pair : ({p,q} : Finset ℕ) = (s+1).primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact hp.mem_primeFactors ps (by omega)
      exact hq.mem_primeFactors qs (by omega)
    rw [Finset.card_pair ne]
    omega
  have bases (d : ℕ) (pr : d.Prime) (dvd : d ∣ U*W) : d=p ∨ d=q := by
    have h := pr.mem_primeFactors (support d pr dvd).1 (by omega)
    rwa [←pair, Finset.mem_insert, Finset.mem_singleton] at h
  let k := U.primeFactorsList.length
  let n := W.primeFactorsList.length
  have u : U = p^k := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    exact (bases d hd (dvd_mul_of_dvd_left dvd W)).resolve_right (fun e =>
      dis d hd dvd (e.symm ▸ dw))
  have w : W = q^n := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    exact (bases d hd (dvd_mul_of_dvd_right dvd U)).resolve_left (fun e =>
      dis d hd (e.symm ▸ du) dvd)
  have px : p ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
    (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right du _) (by omega)))
  have qx : q ∣ x+2 := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
    (hq.mem_primeFactors (show q ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right dw _) (by omega)))
  let a := (s+1).factorization p
  let b := (s+1).factorization q
  have split : s+1 = p^a*q^b := by
    have h := Nat.prod_primeFactors_pow_factorization (show s+1 ≠ 0 by omega)
    rw [←pair,Finset.prod_pair ne] at h
    exact h
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  rw [u] at l
  rw [w] at r
  have f : 2*p^k = 2 + (x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*q^n = 2 + x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have pa : 1 < p^a := one_lt_pow₀ hp.one_lt (hp.factorization_pos_of_dvd (by omega) ps).ne'
  have qb : 1 < q^b := one_lt_pow₀ hq.one_lt (hq.factorization_pos_of_dvd (by omega) qs).ne'
  have kp : 0 < k := by by_contra! hk; rw [show k=0 by omega,pow_zero] at u; omega
  have large := split_period pa qb (((Nat.coprime_primes hp hq).mpr ne).pow_left a |>.pow_right b)
    split kp (period_power a (period_of_column (m:=x+1) f)) (period_power b (period_of_column g))
  have size := split_size (k:=k) (l:=n) hx hp hq ne px qx split (by linarith only [f])
    (by have h := congrArg (fun z => z*(x+2)*s) (Nat.sub_add_cancel (by omega : 1 ≤ x))
        linarith only [h,g])
  have small := common_power_small hx lt same l r eq size
  omega

#print axioms multiplier_three

end ErdosWoods.Three.Benelux.Shared
