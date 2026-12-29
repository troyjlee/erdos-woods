import Three.BeneluxQuotSplit
import Three.BeneluxRecipSplit

/-!
# Common periods after restricting the endpoint primes

The full set of primes dividing s+1 can be larger than the set occurring
in the endpoint quotients. If only two bases remain, any common divisor of
their periods modulo s is at most three, provided s < 8(x+1)³.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared

/-- A test for a divisor of the period of p using a possibly much shorter
period of a power of p. -/
theorem period_certificate {s p d : ℕ} (k : ℕ) (hd : 0 < d)
    (test : ∀ i : Fin (d+1), (p^k)^i.val ≡ 1 [MOD s] ↔ (i.val = 0 ∨ i.val = d)) :
    ∀ n : ℕ, p^n ≡ 1 [MOD s] → d ∣ n := by
  intro n hn
  have f := hn.pow k
  rw [Nat.pow_right_comm,one_pow] at f
  have t : (p^k)^d ≡ 1 [MOD s] := (test ⟨d,by omega⟩).mpr (.inr rfl)
  have g := (t.pow (n/d)).mul_left ((p^k)^(n%d))
  rw [←pow_mul (p^k) d,←pow_add,Nat.mod_add_div,one_pow,mul_one] at g
  have le := Nat.mod_lt n hd
  have r : n%d = 0 ∨ n%d = d := (test ⟨n%d,by omega⟩).mp (g.symm.trans f)
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem one_mod {s m U : ℕ} (h : 2*U=2+m*(m+1)*s) : U ≡ 1 [MOD s] := by
  have even : 2 ∣ m*(m+1) := by
    rcases (show 2 ∣ m ∨ 2 ∣ m+1 by omega) with a|a
    · exact dvd_mul_of_dvd_left a _
    exact dvd_mul_of_dvd_right a _
  obtain ⟨z,hz⟩ := even
  rw [hz] at h
  rw [show U=1+s*z by linarith only [h]]
  simp [Nat.ModEq]

/-- This test only uses the actual primes of U W. Excluding even one
prime from the support of s+1 can make it applicable. -/
theorem quotient_period {x y s U W a b d : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (size : s < 8*(x+1)^3)
    (bases : ∀ p : ℕ, p.Prime → p ∣ U*W → p=a ∨ p=b)
    (pa : ∀ n : ℕ, a^n ≡ 1 [MOD s] → d ∣ n)
    (pb : ∀ n : ℕ, b^n ≡ 1 [MOD s] → d ∣ n) : d ≤ 3 := by
  obtain ⟨up,wp,cp,_⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  obtain ⟨q,hq,dw⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  have dis (t : ℕ) (pr : t.Prime) (h : t ∣ U) (k : t ∣ W) : False := by
    have v := Nat.dvd_gcd h k
    rw [cp.gcd_eq_one] at v
    exact pr.not_dvd_one v
  have ne : p ≠ q := by rintro e; exact dis p hp du (e.symm ▸ dw)
  have pp := bases p hp (dvd_mul_of_dvd_left du W)
  have qq := bases q hq (dvd_mul_of_dvd_right dw U)
  let k := U.primeFactorsList.length
  let n := W.primeFactorsList.length
  have u : U = p^k := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro t ht dvd
    have := bases t ht (dvd_mul_of_dvd_left dvd W)
    have miss : t ≠ q := fun e => dis t ht dvd (e.symm ▸ dw)
    omega
  have w : W = q^n := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro t ht dvd
    have := bases t ht (dvd_mul_of_dvd_right dvd U)
    have miss : t ≠ p := fun e => dis t ht (e.symm ▸ du) dvd
    omega
  rw [u] at l
  rw [w] at r
  have e : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have f : p^k ≡ 1 [MOD s] := by
    apply one_mod (m:=x+1)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : q^n ≡ 1 [MOD s] := by
    apply one_mod (m:=x)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have dk : d ∣ k := by rcases pp with rfl|rfl; exact pa _ f; exact pb _ f
  have dn : d ∣ n := by rcases qq with rfl|rfl; exact pa _ g; exact pb _ g
  have kp : 0 < k := by by_contra! hk; rw [show k=0 by omega,pow_zero] at u; omega
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ kp) (Nat.dvd_gcd dk dn)).trans
    (common_power_small hx lt same l r eq size)

/-- The square part of 396 forces 3 into the center. Thus the endpoint
bases are 7 and 19, whose periods modulo 398 are both multiples of 9. -/
theorem three_ninety_eight {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*398) : False := by
  have three : 3 ∣ x+1 := by
    rcases centre_split (d:=11) (n:=6) hx lt same l m r eq
        Nat.prime_eleven.squarefree (by decide) with h | ⟨p,hp,h₂,h₆,hx',_⟩
    · exact False.elim ((by decide : ¬8 ∣ (6:ℕ)) h.1)
    have dv : p ∣ 3 := (hp.dvd_mul.mp (show p ∣ 2*3 from h₆)).resolve_left
      (fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dv) ▸ hx'
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,_,_,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have bases (p : ℕ) (hp : p.Prime) (dv : p ∣ U*W) : p=7 ∨ p=19 := by
    obtain ⟨ds,miss⟩ := supp p hp dv
    rcases hp.dvd_mul.mp (show p ∣ 3*(7*19) from ds) with d|d
    · exact False.elim (miss (d.trans three))
    exact (hp.dvd_mul.mp d).imp (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  have size : 398 < 8*(x+1)^3 := by
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
    have alt := bases p hp (dvd_mul_of_dvd_left dv _)
    have dx : p ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right dv _) (by omega)))
    have le := Nat.le_of_dvd (by omega : 0 < x) dx
    exact lt_of_lt_of_le (by decide : 398 < 8*8^3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h := quotient_period (d:=9) hx lt same l r eq size bases
    (period_certificate 11 (by decide) (by decide +kernel))
    (period_certificate 2 (by decide) (by decide +kernel))
  omega

#print axioms quotient_period
#print axioms three_ninety_eight
end ErdosWoods.Three.Benelux.Shared
