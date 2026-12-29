import Three.BeneluxQuotAdjacent
import Three.BeneluxRecipPeriod

/-!
# Isolating a pure endpoint when only three primes are available

Two nontrivial coprime quotients supported on three primes cannot both
use two of them. At multiplier 531, the order condition on the pure
endpoint and the center forces two adjacent twenty-ninth powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Shared

theorem pure_endpoint {U W a b c : ℕ} (up : 1<U) (wp : 1<W) (cp : U.Coprime W)
    (support : ∀ p : ℕ, p.Prime → p ∣ U*W → p=a ∨ p=b ∨ p=c) :
    ∃ p : ℕ, (p=a ∨ p=b ∨ p=c) ∧ ∃ n : ℕ, U=p^n ∨ W=p^n := by
  obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  have pa := support p hp (dvd_mul_of_dvd_left du W)
  by_cases one : ∀ t : ℕ, t.Prime → t ∣ U → t=p
  · exact ⟨p,pa,_,.inl (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {t} => one t))⟩
  push Not at one
  obtain ⟨q,hq,dq,ne⟩ := one
  have qa := support q hq (dvd_mul_of_dvd_left dq W)
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  have ra := support r hr (dvd_mul_of_dvd_right dr U)
  have separate (f g : ℕ) (hf : f.Prime) (df : f ∣ U) (dg : g ∣ W) : g ≠ f := by
    rintro rfl
    have h := Nat.dvd_gcd df dg
    rw [cp.gcd_eq_one] at h
    exact hf.not_dvd_one h
  have rp := separate p r hp du dr
  have rq := separate q r hq dq dr
  refine ⟨r,ra,W.primeFactorsList.length,.inr ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro t ht dt
  have ta := support t ht (dvd_mul_of_dvd_right dt U)
  have tp := separate p t hp du dt
  have tq := separate q t hq dq dt
  omega

private theorem extract {p N : ℕ} (base : p=2 ∨ p=7 ∨ p=19 ∨ p=23)
    (h : N ≡ 1 [MOD 59]) (n : ℕ) (e : N=p^n) : ∃ z : ℕ, N=z^29 := by
  have cert : ∀ k : ℕ, p^k ≡ 1 [MOD 59] → 29 ∣ k := by
    rcases base with rfl|rfl|rfl|rfl <;> exact period_certificate 2 (by decide) (by decide +kernel)
  obtain ⟨i,hi⟩ := cert n (e ▸ h)
  exact ⟨p^i,by rw [e,hi,mul_comm 29,pow_mul]⟩

theorem five_thirty_one {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*531) : False := by
  obtain ⟨U,l⟩ := l
  obtain ⟨V,m⟩ := m
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y=2*x+x*(x+1)*(x+2)*531 := by omega
  have u : U ≡ 1 [MOD 59] := by
    apply Nat.ModEq.of_dvd (by decide : 59 ∣ 531)
    apply period_even (m:=x+1)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    linarith only [e,l]
  have w : W ≡ 1 [MOD 59] := by
    apply Nat.ModEq.of_dvd (by decide : 59 ∣ 531)
    apply period_even (m:=x)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [e,r]
  have v : 2*V=2+531*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [e,m]
  have vr : V ≡ 1 [MOD 59] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 59 2 = 1)
    rw [v,mul_one]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (by decide : 59 ∣ 531) (x*(x+2)))).add_left 2)
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←m];omega)
  have center (p : ℕ) (hp : p.Prime) (d : p ∣ V) : p=23 ∧ p ∣ x+1 := by
    have dx := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+1 by rw [m];exact dvd_mul_of_dvd_right d _) (by omega)))
    have di : p ∣ 23^2 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
      rw [show 2*V+23^2=531*(x+1)^2 by linarith only [v]]
      exact dvd_mul_of_dvd_right (dvd_pow dx (by decide)) _
    exact ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow di),dx⟩
  obtain ⟨t,ht,dt⟩ := Nat.exists_prime_and_dvd (show V≠1 by omega)
  obtain ⟨rfl,dx⟩ := center t ht dt
  have size : 531 < 8*(x+1)^3 := lt_of_lt_of_le (by decide : 531 < 8*23^3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) dx) _))
  have ve : V=23^V.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun {p} hp d => (center p hp d).1)
  obtain ⟨a,va⟩ := extract (by decide : 23=2 ∨ 23=7 ∨ 23=19 ∨ 23=23) vr _ ve
  have bases (p : ℕ) (hp : p.Prime) (d : p ∣ U*W) : p=2 ∨ p=7 ∨ p=19 := by
    have h : p ∣ 2^2*(7*19) := (supp p hp d).1
    rcases hp.dvd_mul.mp h with left|right
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow left))
    exact .inr ((hp.dvd_mul.mp right).imp (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp)
  obtain ⟨p,base,n,ha|ha⟩ := pure_endpoint up wp cp bases
  · obtain ⟨b,ub⟩ := extract (p:=p) (by clear * - base;omega) u n ha
    have clash := (adjacent_gcd hx lt same l m r eq size ub va (pow_one W).symm
      (by decide) (by decide) (by decide)).1
    exact (by decide : ¬Nat.gcd 29 29 ∣ 3) clash
  · obtain ⟨b,wb⟩ := extract (p:=p) (by clear * - base;omega) w n ha
    have clash := (adjacent_gcd hx lt same l m r eq size (pow_one U).symm va wb
      (by decide) (by decide) (by decide)).2
    exact (by decide : ¬Nat.gcd 29 29 ∣ 3) clash

#print axioms five_thirty_one
end ErdosWoods.Three.Benelux.Shared
