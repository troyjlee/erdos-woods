import Three.BeneluxTraceEnvelope

/-!
# Three prime factors force large primes and a bounded parameter

If m = p q r with p ≤ q ≤ r all odd primes then p q is 1 modulo 4.
At stride r the dyadic estimate has a power of two with exponent
(p q − 1) / 2. Absorbing the prefactor and taking q-th roots leaves
z² < 2^(p+1), with the least prime on the right.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride

private theorem prefactor {q : ℕ} (hi : 19≤q) :
    (5*(q*q+4))^2 ≤ 16*2^(q+1) := by
  induction q,hi using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    have w : 3*(5*((q+1)*(q+1)+4)) ≤ 4*(5*(q*q+4)) := by nlinarith
    rw [pow_succ 2 (q+1)]
    nlinarith only [Nat.pow_le_pow_left w 2,ih,Nat.zero_le (2^(q+1))]

theorem envelope_pair {p q : ℕ} (pq : p≤q) (hi : 19≤q) (co : (p*q)%4=1) :
    (envelope (p*q))^2 ≤ (2^(p+1))^q := by
  have b : 4*(p*q/4) ≤ q*q := le_trans (Nat.mul_div_le _ _) (Nat.mul_le_mul_right q pq)
  have fq : (5*(p*q/4+1))^2 ≤ 2^(q+1) := by
    have sq := Nat.pow_le_pow_left (show 4*(5*(p*q/4+1)) ≤ 5*(q*q+4) by omega) 2
    rw [mul_pow] at sq
    have := prefactor hi
    omega
  rw [envelope,mul_pow,←pow_mul,←pow_mul,show 4=2^2 by decide,←pow_mul]
  rw [show (p+1)*q=(q+1)+2*(p*q/4*2) by rw [add_mul,one_mul];omega,pow_add]
  exact Nat.mul_le_mul_right _ fq

private theorem small_check (p q : Fin 19) (a : p.val%4=3) (b : q.val%4=3)
    (c : p.val≤q.val) :
    envelope (p.val*q.val) ≤ (64*p.val)^q.val := by
  revert p q
  decide +kernel

variable {z m : ℕ} (st : Stride z m)
include st

theorem odd_scale {k : ℕ} (odd : Odd m) (dv : k∣m) (dk : k∣z) :
    64*k ≤ z := by
  have o := Odd.of_dvd_nat odd dv
  have cp : Nat.Coprime 64 k := Nat.Coprime.pow_left 6 (Nat.coprime_two_left.mpr o)
  have f := st.oddCase.resolve_left (by have := Nat.odd_iff.mp odd;omega)
  exact Nat.le_of_dvd (by have := st.high;omega)
    (cp.mul_dvd_of_dvd_of_dvd (by exact_mod_cast f) dk)

theorem triple {p q r : ℕ} (de : m=p*q*r) (odd : Odd m) (hp : p.Prime)
    (pq : p≤q) (qr : q≤r) (a : p%4=3) (b : q%4=3) :
    z^2 < 2^(p+1) ∧ 23≤p ∧ (m∣z → 47≤p) ∧ (47≤p ∨ m=p^3) := by
  have co : (p*q)%4=1 := by rw [Nat.mul_mod,a,b]
  have lo : 1<p*q := by nlinarith [hp.two_le]
  have dv : p∣m := ⟨q*r,by rw [de,mul_assoc]⟩
  have hh := st.odd_scale odd dv (st.support hp dv)
  have u := st.exp_stride (de.trans (mul_comm _ _)) co lo
  have v := lt_of_le_of_lt (Nat.pow_le_pow_right (by have := st.high;omega : 0<z) qr) u
  have hi : 19≤q := by
    by_contra! bad
    have f := small_check ⟨p,by omega⟩ ⟨q,bad⟩ a b pq
    exact v.not_ge (f.trans (Nat.pow_le_pow_left hh q))
  have lim : z^2 < 2^(p+1) := by
    apply (Nat.pow_lt_pow_iff_left (show q≠0 by omega)).mp
    rw [←pow_mul,mul_comm 2,pow_mul]
    exact lt_of_lt_of_le ((Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr v)
      (envelope_pair pq hi co)
  have min : 23≤p := by
    by_contra! bad
    have chk : ∀ p : Fin 23, p.val%4=3 → 2^(p.val+1) ≤ (64*p.val)^2 := by decide +kernel
    exact lim.not_ge ((chk ⟨p,bad⟩ a).trans (Nat.pow_le_pow_left hh 2))
  have bound (h : m∣z) : 47≤p := by
    by_contra! bad
    have chk : ∀ p : Fin 47, p.val%4=3 → 2^(p.val+1) ≤ (64*p.val^3)^2 := by decide +kernel
    have c : p^3≤m := by
      rw [de,pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ pq) (by omega)
    exact lim.not_ge ((chk ⟨p,bad⟩ a).trans (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left 64 c).trans (st.odd_scale odd (dvd_refl _) h)) 2))
  refine ⟨lim,min,bound,?_⟩
  have big : 5≤m := le_trans (show 5≤p by omega) (Nat.le_of_dvd st.mp dv)
  rcases st.dvd_or_cube big (by have := Nat.odd_iff.mp odd;omega) with d|⟨w,hw,g⟩
  · exact .inl (bound d)
  right
  have e := (Nat.prime_dvd_prime_iff_eq hp hw).mp (hp.dvd_of_dvd_pow (g ▸ dv : p∣w^3))
  rwa [e]

#print axioms triple
end ErdosWoods.Three.Benelux.Vieta.Stride
