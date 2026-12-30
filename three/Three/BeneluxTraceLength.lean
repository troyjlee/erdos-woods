import Three.BeneluxTraceSecond

/-! # Multiplicity and parameter divisibility at the first index -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride

private theorem prepend {p u : ℕ} (hp : p.Prime) (hu : u≠0) :
    (p*u).primeFactorsList.length=u.primeFactorsList.length+1 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hu).length_eq,List.length_append,
    Nat.primeFactorsList_prime hp]
  simp [add_comm]

variable {z m : ℕ} (st : Stride z m)
include st

theorem length_le (big : 5≤m) (eight : ¬8∣m) : m.primeFactorsList.length ≤ 3 := by
  rcases Nat.even_or_odd m with h|h
  · obtain ⟨p,_,hp,_,e|e⟩ := st.even_shape big eight (even_iff_two_dvd.mp h)
    · rw [e,prepend Nat.prime_two hp.ne_zero,Nat.primeFactorsList_prime hp];simp
    rw [e,show 4*p=2*(2*p) by omega,prepend Nat.prime_two (by have := hp.pos;omega),
      prepend Nat.prime_two hp.ne_zero,Nat.primeFactorsList_prime hp];simp
  rcases st.odd_shape (by omega) h with hp|⟨p,q,e,hp,hq,_⟩|⟨p,q,r,e,hp,hq,hr,_⟩
  · rw [Nat.primeFactorsList_prime hp];simp
  · rw [e,prepend hp hq.ne_zero,Nat.primeFactorsList_prime hq];simp
  rw [e,mul_assoc,prepend hp (mul_ne_zero hq.ne_zero hr.ne_zero),prepend hq hr.ne_zero,
    Nat.primeFactorsList_prime hr];simp

theorem dvd_or_cube (big : 5≤m) (eight : ¬8∣m) : m∣z ∨ ∃ p : ℕ, p.Prime ∧ m=p^3 := by
  have zp : z≠0 := by have := st.high;omega
  have mp := st.mp.ne'
  by_cases h : m∣z
  · exact .inl h
  right
  have l : ∃ p, z.factorization p < m.factorization p := by
    by_contra! l
    exact h ((Nat.factorization_le_iff_dvd mp zp).mp l)
  obtain ⟨p,l⟩ := l
  have hp : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime m bad] at l;omega
  have dp : p∣m := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at l;omega
  have a := hp.factorization_pos_of_dvd zp (st.support hp dp)
  have pp := hp.pos
  obtain ⟨u,f⟩ := st.cl
  have b := congrArg (fun t : ℕ => t.factorization p) f
  have up : u≠0 := by rintro rfl;simp [mp,zp] at f
  rw [Nat.factorization_mul zp mp,Nat.factorization_mul up up,Finsupp.add_apply,
    Finsupp.add_apply] at b
  have d : p^3∣m := (pow_dvd_pow p (by omega : 3≤m.factorization p)).trans
    (Nat.ordProj_dvd m p)
  obtain ⟨v,e⟩ := d
  refine ⟨p,hp,?_⟩
  have v0 : v≠0 := by rintro rfl;simp [mp] at e
  have len := st.length_le big eight
  rw [e,show p^3*v=p*(p*(p*v)) by ring,prepend hp (by positivity),
    prepend hp (by positivity),prepend hp v0] at len
  have r := Nat.prod_primeFactorsList v0
  rw [List.eq_nil_of_length_eq_zero (by omega : v.primeFactorsList.length=0)] at r
  simp at r
  rw [e,←r,mul_one]

#print axioms dvd_or_cube
end ErdosWoods.Three.Benelux.Vieta.Stride
