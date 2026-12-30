import Three.BeneluxSignJacobi
import Three.BeneluxScoreResidue
import Three.BeneluxQuotFree

/-!
# A third prime outside the endpoint quotients

Once a prime q of s+1 is known to be absent, a support of size three
leaves a single prime base on each side. The endpoint Pell obstruction
forces at least one exponent to be odd, so the corresponding base has
odd order modulo s. It is also a square modulo every odd factor of X.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem isolated {s A B q : ℕ}
    (hp : 1 < A) (hb : 1 < B) (cp : A.Coprime B)
    (supp : ∀ p : ℕ, p.Prime → p ∣ A*B → p ∣ s+1)
    (hq : q.Prime) (dq : q ∣ s+1) (miss : ¬q ∣ A*B)
    (few : (s+1).primeFactors.card ≤ 3) :
    ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ A ∧ A=p^k := by
  obtain ⟨p,pr,da⟩ := Nat.exists_prime_and_dvd hp.ne'
  obtain ⟨r,rr,db⟩ := Nat.exists_prime_and_dvd hb.ne'
  have ps := supp p pr (dvd_mul_of_dvd_left da B)
  have rs := supp r rr (dvd_mul_of_dvd_right db A)
  have pq : p ≠ q := by rintro rfl;exact miss (dvd_mul_of_dvd_left da _)
  have rq : r ≠ q := by rintro rfl;exact miss (dvd_mul_of_dvd_right db _)
  have nr (u : ℕ) (hu : u.Prime) (du : u ∣ A) : u ≠ r := by
    rintro rfl
    exact hu.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd du db)
  have subset : ({p,r,q} : Finset ℕ) ⊆ (s+1).primeFactors := by
    intro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact pr.mem_primeFactors ps (by omega)
    · exact rr.mem_primeFactors rs (by omega)
    · exact hq.mem_primeFactors dq (by omega)
  have all : ({p,r,q} : Finset ℕ) = (s+1).primeFactors := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [Finset.card_insert_of_notMem (by simp [nr p pr da,pq]),Finset.card_pair rq]
    exact few
  refine ⟨p,A.primeFactorsList.length,pr,ps,da,
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro t ht dt
  have d := dvd_mul_of_dvd_left dt B
  have mem := ht.mem_primeFactors (supp t ht d) (by omega)
  rw [←all,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  exact mem.resolve_right (fun e => e.elim (nr t ht dt) (fun f => miss (f ▸ d)))

/-- The two endpoint quotients must be pure powers when the endpoint
multiplier has at most three primes and misses one at the endpoints. -/
theorem missing_powers {x y s q U W : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hq : q.Prime) (dq : q ∣ s+1) (miss : ¬q ∣ x*(x+2))
    (few : (s+1).primeFactors.card ≤ 3) :
    (∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ U ∧ U=p^k) ∧
    (∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ W ∧ W=p^k) := by
  obtain ⟨up,wp,cp,supp⟩ := endpoint_support hx lt (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset l r eq
  have bad : ¬q ∣ U*W := by
    intro h
    apply miss
    rcases hq.dvd_mul.mp h with u|w
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors
        ((same 0 (by decide)).symm.subset (hq.mem_primeFactors
          (show q ∣ y by rw [l];exact dvd_mul_of_dvd_right u _) (by omega)))) _
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors
      ((same 2 (by decide)).symm.subset (hq.mem_primeFactors
        (show q ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right w _) (by omega)))) _
  constructor
  · exact isolated up wp cp (fun p hp dp => (supp p hp dp).1) hq dq bad few
  rw [mul_comm] at bad supp
  exact isolated wp up cp.symm (fun p hp dp => (supp p hp dp).1) hq dq bad few

private theorem odd_column {x y s U W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (r : y+2=(x+2)*W)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (up : ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ U ∧ U=p^k)
    (wp : ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ W ∧ W=p^k) :
    ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ U*W ∧
      p^(2*k+1) ≡ 1 [MOD s] ∧ 2*p^(2*k+1) ≡ 2 [MOD s*(x+1)] ∧
      (2*p^(2*k+1)=2+s*(x+1)*(x+2) ∨ 2*p^(2*k+1)=2+s*(x+1)*x) := by
  obtain ⟨p,i,hp,dp,du,pu⟩ := up
  obtain ⟨q,j,hq,dq,dw,qw⟩ := wp
  have e : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  have u : 2*U=2+s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    linarith only [e,l]
  have w : 2*W=2+s*(x+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [e,r]
  rcases Nat.even_or_odd i with ⟨a,ea⟩|⟨a,ea⟩
  · rcases Nat.even_or_odd j with ⟨b,eb⟩|⟨b,eb⟩
    · exfalso
      exact endpoint_no_squares hx lt same ⟨p^a,q^b,by rw [l,pu,ea,pow_add,pow_two],
        by rw [r,qw,eb,pow_add,pow_two]⟩
    refine ⟨q,b,hq,dq,dvd_mul_of_dvd_right dw _,?_⟩
    rw [←eb,←qw]
    exact ⟨period_even (m:=x) (by linarith only [w]),by rw [w];simp [Nat.ModEq],.inr w⟩
  refine ⟨p,a,hp,dp,dvd_mul_of_dvd_left du _,?_⟩
  rw [←ea,←pu]
  exact ⟨period_even (m:=x+1) (by linarith only [u]),by rw [u];simp [Nat.ModEq],.inl u⟩

private theorem reduce_three {p k : ℕ} (h : p^(2*k+1) ≡ 1 [MOD 3]) : p%3=1 := by
  have z : ¬3 ∣ p := by
    intro d
    exact (by decide : ¬3 ∣ 1) ((h.dvd_iff (dvd_refl 3)).mp
      (dvd_pow d (by omega)))
  have a : p^2 ≡ 1 [MOD 3] := by
    rw [Nat.ModEq,Nat.pow_mod]
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [h]
  rw [pow_succ,pow_mul] at h
  have t := ((a.pow k).mul_right p).symm.trans h
  rw [one_pow,one_mul] at t
  exact t

private theorem reduce_eight {p k : ℕ} (op : ¬2 ∣ p) : p^(2*k+1) ≡ p [MOD 8] := by
  have a : p^2 ≡ 1 [MOD 8] := by
    rw [Nat.ModEq,Nat.pow_mod]
    rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;> rw [h]
  rw [pow_succ,pow_mul]
  simpa using (a.pow k).mul_right p

private theorem fourth {x y s A : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ev : 2 ∣ x ∨ 8 ∣ s) (ne : s%4≠2)
    (odd : ¬2 ∣ A) (per : A ≡ 1 [MOD s])
    (form : 2*A=2+s*(x+1)*(x+2) ∨ 2*A=2+s*(x+1)*x) : A%4=1 := by
  by_cases dv : 4 ∣ s
  · exact per.of_dvd dv
  have os : ¬2 ∣ s := by omega
  have ex : 2 ∣ x := by omega
  have cmp := triple_mod_eight hx (hx.trans lt) same
  have align : x%8=y%8 := by
    rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with d|d
    · have := d.trans l; omega
    have := d.trans r; omega
  have ds : 16 ∣ x*(x+1)*(x+2) := by
    have cp := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr
      (show s%2=1 by omega))).symm.pow_left 4
    exact cp.dvd_of_dvd_mul_right (by rw [←eq];omega)
  have full : 8 ∣ x ∨ 8 ∣ x+2 := by
    have test : ∀ v : Fin 16, v.val*(v.val+1)*(v.val+2)%16=0 → 2 ∣ v.val →
        8 ∣ v.val ∨ 8 ∣ v.val+2 := by decide
    have a : x%16 ≡ x [MOD 16] := Nat.mod_mod _ _
    have t := test ⟨x%16,Nat.mod_lt _ (by decide)⟩
      (Eq.trans ((a.mul (a.add_right 1)).mul (a.add_right 2)) (Nat.mod_eq_zero_of_dvd ds))
    simp only at t
    omega
  have co : Nat.Coprime 4 (s*(x+1)) :=
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show s%2=1 by omega))).symm.mul_right
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show (x+1)%2=1 by omega))).symm).pow_left 2
  rcases form with f|f
  · have d := co.dvd_of_dvd_mul_left (show 4 ∣ s*(x+1)*(x+2) by omega)
    have := dvd_mul_of_dvd_right (show 8 ∣ x+2 by omega) (s*(x+1))
    omega
  have d := co.dvd_of_dvd_mul_left (show 4 ∣ s*(x+1)*x by omega)
  have := dvd_mul_of_dvd_right (show 8 ∣ x by omega) (s*(x+1))
  omega

/-- If a prime is unavailable to the endpoints, then a multiplier
supported on at most three primes forces a prime base of odd order.
The order condition is simultaneous at s and the odd part of X. -/
theorem odd_base {x y s q : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ev : 2 ∣ x ∨ 8 ∣ s) (ctr : 3 ∣ x+1)
    (hq : q.Prime) (dq : q ∣ s+1) (miss : ¬q ∣ x*(x+2))
    (few : (s+1).primeFactors.card ≤ 3) :
    ∃ p k : ℕ, p.Prime ∧ p ∣ s+1 ∧ p ∣ x*(x+2) ∧
      p%3=1 ∧ (s%4≠2 → p%12=1) ∧ (8 ∣ s → p%24=1) ∧
      p^(2*k+1) ≡ 1 [MOD s] ∧ 2*p^(2*k+1) ≡ 2 [MOD s*(x+1)] := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨a,b⟩ := missing_powers (by omega) lt same l r eq hq dq miss few
  obtain ⟨p,k,hp,dp,usep,period,res,f⟩ := odd_column hx lt same l r eq a b
  have h3 : p%3=1 := by
    apply reduce_three (k:=k)
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 3 2=1 by decide)
    rw [mul_one]
    exact res.of_dvd (dvd_mul_of_dvd_right ctr _)
  have op : ¬2 ∣ p := fun d =>
    (show p ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
  have a8 := reduce_eight (k:=k) op
  refine ⟨p,k,hp,dp,?_,h3,?_,?_,period,res⟩
  · rcases hp.dvd_mul.mp usep with u|w
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors
        ((same 0 (by decide)).symm.subset (hp.mem_primeFactors
          (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right u _) (by omega)))) _
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors
      ((same 2 (by decide)).symm.subset (hp.mem_primeFactors
        (show p ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right w _) (by omega)))) _
  · intro ne
    have pow : ¬2 ∣ p^(2*k+1) := fun d => op (Nat.prime_two.dvd_of_dvd_pow d)
    have t := fourth (by omega) lt same ⟨U,l⟩ ⟨W,r⟩ eq ev ne pow period f
    rw [Nat.ModEq] at a8
    omega
  intro e8
  have h : p%8=1 := a8.symm.trans (period.of_dvd e8)
  omega

/-- Under the sign obstruction the absence of any suitable prime base
forces at least four distinct prime factors in s+1. -/
theorem four_sign {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ev : 2 ∣ x ∨ 8 ∣ s) (ctr : 3 ∣ x+1) (res : ¬3 ∣ s)
    (none : ∀ p : ℕ, p.Prime → p ∣ s+1 → p%3=1 → (s%4≠2 → p%12=1) →
      (8 ∣ s → p%24=1) → ∀ k : ℕ, ¬p^(2*k+1) ≡ 1 [MOD s]) :
    4 ≤ (s+1).primeFactors.card := by
  have missing : ∃ q : ℕ, q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x*(x+2) := by
    rcases (show s%3=1 ∨ s%3=2 by omega) with one|two
    · obtain ⟨V,m⟩ := m
      obtain ⟨q,hq,_,dv,_,_,miss⟩ := unused_prime (by omega) lt same l m r eq ev ctr one
      exact ⟨q,hq,dv,miss⟩
    exact ⟨3,Nat.prime_three,by omega,fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (by omega) (by omega)⟩
  obtain ⟨q,hq,dv,miss⟩ := missing
  by_contra! few
  obtain ⟨p,k,hp,dp,_,a,b,c,d,_⟩ := odd_base hx lt same l r eq ev ctr hq dv miss (by omega)
  exact none p hp dp a b c k d

#print axioms odd_base
#print axioms four_sign
end ErdosWoods.Three.Benelux.Shared
