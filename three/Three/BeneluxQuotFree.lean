import Three.BeneluxQuotBases

/-!
# Independence of the endpoint quotients and the multiplier s+1

A power of s+1 cannot be a product of powers of U and W. Since U
and W are coprime, such an equality would split s+1 into two coprime
factors A and B that depend multiplicatively on U and W respectively.
The period bound contradicts spacing just as for two prime powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Shared

private theorem powered_factor {s U A b n : ℕ} (up : 1 < U) (bp : 0 < b)
    (eq : U^b=A^n) (le : A ≤ U) (per : U ≡ 1 [MOD s]) :
    1 < A ∧ A ∣ U ∧ ∃ p k : ℕ, 0 < k ∧ U=p^k ∧ A^k ≡ 1 [MOD s] := by
  have big : 1 < A^n := eq ▸ one_lt_pow₀ up bp.ne'
  have ap : 1 < A := by
    by_contra! small
    have t := Nat.pow_le_pow_left small n
    rw [one_pow] at t
    omega
  have bn : b ≤ n := by
    by_contra! gt
    have h := (Nat.pow_le_pow_left le b).trans_eq eq
    exact (Nat.pow_lt_pow_right ap gt).not_ge h
  have dv : A ∣ U := (Nat.pow_dvd_pow_iff bp.ne').mp
    ((Nat.pow_dvd_pow A bn).trans eq.symm.dvd)
  obtain ⟨p,hp,h⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl bp.ne') eq
  let k := n / b.gcd n
  have kp : 0 < k := by
    change U=p^k at hp
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at hp
    omega
  refine ⟨ap,dv,p,k,kp,hp,?_⟩
  have t := per.pow (b/b.gcd n)
  rw [hp,one_pow,Nat.pow_right_comm] at t
  rw [h]
  exact t

private theorem period_even {s m U : ℕ} (h : 2*U=2+m*(m+1)*s) :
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

/-- Neither an individual quotient nor any product of their positive powers
is multiplicatively dependent on the endpoint multiplier. -/
theorem quotient_no_product {x y s U W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    {n b c : ℕ} (np : 0 < n) : U^b*W^c ≠ (s+1)^n := by
  intro h
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have bp : 0 < b := by
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
    have ds := (support p hp (dvd_mul_of_dvd_left dv _)).1
    have t := ds.trans (dvd_pow_self (s+1) np.ne')
    rw [←h] at t
    have cn := hp.not_dvd_one
    by_contra! low
    rw [show b=0 by omega,pow_zero,one_mul] at t
    have f := Nat.dvd_gcd dv (hp.dvd_of_dvd_pow t)
    rw [cp.gcd_eq_one] at f
    exact cn f
  have cq : 0 < c := by
    obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
    have ds := (support q hq (dvd_mul_of_dvd_right dv _)).1
    have t := ds.trans (dvd_pow_self (s+1) np.ne')
    rw [←h] at t
    by_contra! low
    rw [show c=0 by omega,pow_zero,mul_one] at t
    have f := Nat.dvd_gcd (hq.dvd_of_dvd_pow t) dv
    rw [cp.gcd_eq_one] at f
    exact hq.not_dvd_one f
  have co := (cp.pow_left b).pow_right c
  obtain ⟨A,a⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) h
  obtain ⟨B,d⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((mul_comm (W^c) (U^b)).trans h)
  have split : s+1=A*B := by
    apply (Nat.pow_left_inj np.ne').mp
    rw [mul_pow,←a,←d,h]
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2 + (x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2 + x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have lo : s+1 ≤ W := by
    have z := Nat.mul_le_mul_right s (by nlinarith : 2 ≤ x*(x+1))
    omega
  have hi : s+1 ≤ U := by
    have z := Nat.mul_le_mul_right s (by nlinarith : 2 ≤ (x+1)*(x+2))
    omega
  have dla : A ∣ s+1 := by rw [split]; exact dvd_mul_right _ _
  have dlb : B ∣ s+1 := by rw [split]; exact dvd_mul_left _ _
  obtain ⟨ap,ua,p,k,kp,pu,pk⟩ := powered_factor up bp a
    ((Nat.le_of_dvd (by omega) dla).trans hi) (period_even (m:=x+1) f)
  obtain ⟨bt,wb,q,j,_,qw,qj⟩ := powered_factor wp cq d
    ((Nat.le_of_dvd (by omega) dlb).trans lo) (period_even g)
  have high := split_period ap bt (Nat.Coprime.of_dvd ua wb cp) split kp pk qj
  have small := split_bound hx lt same l r eq split ua wb
  rw [pu] at l
  rw [qw] at r
  have low := common_power_small hx lt same l r eq small
  omega

private theorem exponent_le {p t i a : ℕ} (hp : 1 < p) (dv : p^i ∣ p^a * t)
    (cp : p.Coprime t) : i ≤ a := by
  have le := Nat.le_of_dvd (show 0 < p^a by positivity) ((cp.pow_left i).dvd_of_dvd_mul_right dv)
  by_contra! lt
  exact (Nat.pow_lt_pow_right hp lt).not_ge le

private theorem independent_of_no_product {U W M : ℕ} (up : 1 < U) (wp : 1 < W)
    (mp : 0 < M) (cp : U.Coprime W)
    (free : ∀ n b c : ℕ, 0 < n → U^b*W^c ≠ M^n)
    {i j k a b c : ℕ} (le : c ≤ k)
    (e : U^i*W^j*M^k = U^a*W^b*M^c) : i=a ∧ j=b ∧ k=c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm c,pow_add,←mul_assoc] at e
  have v := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos mp) e
  have ia := exponent_le up (a:=a) (i:=i)
    (by rw [←v];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (cp.pow_right b)
  have jb := exponent_le wp (a:=b) (i:=j)
    (by rw [mul_comm (W^b),←v];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (cp.symm.pow_right a)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ia
  obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le jb
  rw [pow_add,pow_add, mul_mul_mul_comm (U^i) (U^n) (W^j) (W^o)] at v
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < U^i*W^j) v
  have mz : m=0 := by by_contra! ne; exact free m n o (by omega) h.symm
  rw [mz,pow_zero] at h
  have h1 : U^n=1 := Nat.eq_one_of_dvd_one ((dvd_mul_right _ _).trans h.symm.dvd)
  have h2 : W^o=1 := Nat.eq_one_of_dvd_one ((dvd_mul_left _ _).trans h.symm.dvd)
  have nz : n=0 := (Nat.pow_right_inj up).mp (h1.trans (pow_zero _).symm)
  have oz : o=0 := (Nat.pow_right_inj wp).mp (h2.trans (pow_zero _).symm)
  omega

/-- Multiplicative independence of the two endpoint quotients and s+1,
expressed without integer exponents or negative powers. -/
theorem quotient_independent {x y s U W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    {i j k a b c : ℕ} (e : U^i*W^j*(s+1)^k = U^a*W^b*(s+1)^c) :
    i=a ∧ j=b ∧ k=c := by
  obtain ⟨up,wp,cp,_⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have free (n b c : ℕ) (np : 0 < n) : U^b*W^c ≠ (s+1)^n :=
    quotient_no_product hx lt same l r eq np
  rcases le_total c k with h|h
  · exact independent_of_no_product up wp (by omega) cp free h e
  have t := independent_of_no_product up wp (by omega) cp free h e.symm
  exact ⟨t.1.symm,t.2.1.symm,t.2.2.symm⟩

#print axioms quotient_independent

end ErdosWoods.Three.Benelux.Shared
