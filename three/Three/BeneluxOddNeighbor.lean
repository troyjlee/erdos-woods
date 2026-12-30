import Three.BeneluxDividing

/-!
# A square in the middle of the larger triple

If y+1 is a square, the factorization of y forces at least two
distinct odd primes into x. For y even the key point is that an odd
prime power greater than 9 adjacent to a power of two is a prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Shared

private theorem odd_divisor {B : ℕ} (pure : ∀ q : ℕ, q.Prime → q ∣ B → q=2)
    {d : ℕ} (dd : d ∣ B) (odd : ¬2 ∣ d) : d=1 := by
  by_contra ne
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd ne
  exact odd ((pure q hq (qd.trans dd)) ▸ qd)

private theorem odd_square_near {B t : ℕ}
    (high : 3<t) (odd : ¬2∣t) (pure : ∀ q : ℕ, q.Prime → q ∣ B → q=2)
    (adj : t^2+1=B ∨ B+1=t^2) : False := by
  obtain ⟨u,rfl⟩ : ∃ u, t=2*u+1 := ⟨t/2,by omega⟩
  rcases adj with a|a
  · have d : 2*u^2+2*u+1 ∣ B := ⟨2,by linarith only [a]⟩
    have := odd_divisor pure d (by omega)
    omega
  have e : B=4*u*(u+1) := by linarith only [a]
  have du : u ∣ B := ⟨4*(u+1),by rw [e];ring⟩
  have dv : u+1 ∣ B := ⟨4*u,by rw [e];ring⟩
  rcases (show ¬2∣u ∨ ¬2∣u+1 by omega) with f|f
  · have := odd_divisor pure du f; omega
  have := odd_divisor pure dv f; omega

/-- An odd prime power above 9 next to a power of two has exponent one. -/
theorem odd_power_neighbor {p j B : ℕ} (hp : p.Prime) (ne : p≠2) (high : 9<p^j)
    (pure : ∀ q : ℕ, q.Prime → q ∣ B → q=2)
    (adj : p^j+1=B ∨ B+1=p^j) : p^j=p := by
  have odd : ¬2∣p := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have big := hp.one_lt
  rcases Nat.even_or_odd j with ⟨k,h⟩|⟨k,h⟩
  · rw [h,←two_mul,mul_comm 2,pow_mul] at adj high
    have u : 3 < p^k := by
      by_contra! le
      have := Nat.pow_le_pow_left le 2
      omega
    exact (odd_square_near u (fun d => odd (Nat.prime_two.dvd_of_dvd_pow d)) pure adj).elim
  have pow : ∃ w, (p^2)^k = 1 + (p^2-1)*w := by
    have lt : 1≤p^2 := Nat.one_le_pow _ _ hp.pos
    clear h
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨1+w*p^2,?_⟩
      rw [pow_succ,hw]
      linarith only [Nat.sub_add_cancel lt]
  obtain ⟨w,hw⟩ := pow
  have e : p^j=p+(p-1)*(p+1)*(p*w) := by
    rw [h,pow_succ,pow_mul,hw]
    have t : p^2-1=(p-1)*(p+1) := by rw [mul_comm (p-1)];simpa using Nat.sq_sub_sq p 1
    rw [t];ring
  rw [e] at adj ⊢
  have even (d : ℕ) (ed : 2∣d) : ¬2 ∣ 1+d*(p*w) := by
    have := dvd_mul_of_dvd_left ed (p*w)
    omega
  rcases adj with a|a
  · have d : 1+(p-1)*(p*w) ∣ B := ⟨p+1,by rw [←a];ring⟩
    have := odd_divisor pure d (even _ (by omega))
    linarith only [congrArg (fun z : ℕ => z*(p+1)) this]
  have d : 1+(p+1)*(p*w) ∣ B := ⟨p-1,by
    linarith only [a,Nat.sub_add_cancel (show 1≤p by omega)]⟩
  have := odd_divisor pure d (even _ (by omega))
  linarith only [congrArg (fun z : ℕ => z*(p-1)) this]

private theorem distinct_odd {x y A B : ℕ} (hx : 9<x)
    (same : x.primeFactors=y.primeFactors) (yp : 0<y)
    (big : x<A) (odd : ¬2∣A) (ay : A∣y) (by' : B∣y)
    (adj : A+1=B ∨ B+1=A) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p∣x ∧ q∣x := by
  have on_x {p : ℕ} (hp : p.Prime) (py : p ∣ y) : p ∣ x :=
    Nat.dvd_of_mem_primeFactors (same.symm.subset (hp.mem_primeFactors py yp.ne'))
  obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
  have pn : p≠2 := fun eq => odd (eq ▸ pa)
  have px := on_x hp (pa.trans ay)
  by_contra fail
  have unique (q : ℕ) (hq : q.Prime) (qn : q≠2) (qy : q ∣ y) : q=p := by
    by_contra neq
    exact fail ⟨p,q,hp,hq,pn,qn,(fun h => neq h.symm),px,on_x hq qy⟩
  have eq : A=p^A.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    exact fun hq qa => unique _ hq (fun e => odd (e ▸ qa)) (qa.trans ay)
  have pure (q : ℕ) (hq : q.Prime) (qb : q∣B) : q=2 := by
    by_contra ne
    have pb : p ∣ B := unique q hq ne (qb.trans by') ▸ qb
    apply hp.not_dvd_one
    rcases adj with e|e
    · exact (Nat.dvd_add_iff_right pa).mpr (by rwa [e])
    exact (Nat.dvd_add_iff_right pb).mpr (by rwa [e])
  have bad := odd_power_neighbor (j:=A.primeFactorsList.length) hp pn
    (by rw [←eq]; omega) pure (by rw [←eq];exact adj)
  have := Nat.le_of_dvd (by omega : 0<x) px
  omega

/-- A square center forces two distinct odd primes on the left.
Only the left support and a size comparison are required. -/
theorem square_center_primes {x y : ℕ} (hx : 9<x) (same : x.primeFactors=y.primeFactors)
    (high : 4*(x+1)^2 ≤ y) (sq : IsSquare (y+1)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p∣x ∧ q∣x := by
  obtain ⟨t,ht⟩ := sq
  have big : 2*(x+1)<t := by
    by_contra! e
    linarith only [ht,high,Nat.pow_le_pow_left e 2]
  have yp : 0<y := lt_of_lt_of_le (by positivity) high
  rcases (show (∃ u, t=2*u+1) ∨ (∃ u,t=2*u) by
    rcases (show t%2=1 ∨ t%2=0 by omega) with e|e
    · exact .inl ⟨t/2,by omega⟩
    exact .inr ⟨t/2,by omega⟩) with ⟨u,rfl⟩|⟨u,rfl⟩
  · have uy : u ∣ y := ⟨4*(u+1),by linarith only [ht]⟩
    have vy : u+1 ∣ y := ⟨4*u,by linarith only [ht]⟩
    rcases (show ¬2∣u ∨ ¬2∣u+1 by omega) with a|a
    · exact distinct_odd hx same yp (by omega) a uy vy (.inl rfl)
    exact distinct_odd hx same yp (by omega) a vy uy (.inr rfl)
  have e : y=(2*u-1)*(2*u+1) := by
    have f := Nat.sub_add_cancel (show 1≤2*u by omega)
    linarith only [ht,congrArg (fun z : ℕ => z*(2*u+1)) f]
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show 2*u-1≠1 by omega)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show 2*u+1≠1 by omega)
  have px : p∣x := Nat.dvd_of_mem_primeFactors
    (same.symm.subset (hp.mem_primeFactors (e ▸ dvd_mul_of_dvd_left pd _) yp.ne'))
  have qx : q∣x := Nat.dvd_of_mem_primeFactors
    (same.symm.subset (hq.mem_primeFactors (e ▸ dvd_mul_of_dvd_right qd _) yp.ne'))
  have pn : p≠2 := by rintro rfl;omega
  refine ⟨p,q,hp,hq,pn,by rintro rfl;omega,?_,px,qx⟩
  rintro rfl
  have two : p∣2 := (Nat.dvd_add_iff_right pd).mpr (by rwa [show 2*u-1+2=2*u+1 by omega])
  exact pn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two)

#print axioms odd_power_neighbor
#print axioms square_center_primes
end ErdosWoods.Three.Benelux.Shared
