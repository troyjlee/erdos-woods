import Three.BeneluxTraceMin

/-!
# The middle primes of the odd trace index

When 2n+1 has at least four prime factors counted with multiplicity,
strip the least and the greatest, one copy of each. The remaining
primes all exceed the least prime, and all are 1 modulo 8.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride

private theorem fac_len {p u : ℕ} (hp : p.Prime) (hu : u≠0) :
    (p*u).primeFactorsList.length=u.primeFactorsList.length+1 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hu).length_eq,List.length_append,
    Nat.primeFactorsList_prime hp]
  simp [add_comm]

private theorem take_two {N : ℕ} (pos : 1<N) (long : 4≤N.primeFactorsList.length) :
    ∃ p m r : ℕ, N=p*(r*m) ∧ p=N.minFac ∧ p.Prime ∧ r.Prime ∧
      2≤m.primeFactorsList.length ∧ ∀ q, q.Prime → q∣m → q≤r := by
  let p := N.minFac
  have hp := Nat.minFac_prime pos.ne'
  obtain ⟨u,e⟩ := Nat.minFac_dvd N
  change N=p*u at e
  have up : u≠0 := by rintro rfl;simp at e;omega
  have l : 3≤u.primeFactorsList.length := by
    have q := long.trans_eq (congrArg (fun i => i.primeFactorsList.length) e)
    change 4≤(p*u).primeFactorsList.length at q
    rw [fac_len hp up] at q;omega
  have un : u≠1 := by rintro rfl;simp at l
  have f : u.primeFactors.Nonempty := ⟨u.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime un,Nat.minFac_dvd _,up⟩⟩
  obtain ⟨r,hr,high⟩ := Finset.exists_max_image _ (fun x => x) f
  obtain ⟨pr,⟨m,em⟩,_⟩ := Nat.mem_primeFactors.mp hr
  have mp : m≠0 := by rintro rfl;simp at em;omega
  refine ⟨p,m,r,e.trans (congrArg (p*·) em),rfl,hp,pr,?_,?_⟩
  · rw [em,fac_len pr mp] at l;omega
  intro q hq dv
  exact high q (Nat.mem_primeFactors.mpr ⟨hq,dv.trans ⟨r,em.trans (mul_comm _ _)⟩,up⟩)

variable {z n : ℕ} {b : ℤ}

theorem other_middle (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) (long : 4≤(2*n+1).primeFactorsList.length) :
    ∃ p m r : ℕ, 2*n+1=p*(r*m) ∧ p=(2*n+1).minFac ∧ p.Prime ∧ r.Prime ∧
      p%4=3 ∧ 2≤m.primeFactorsList.length ∧
      ∀ q, q.Prime → q∣m → p<q ∧ q≤r ∧ q%8=1 ∧ (p*q)^2≤2*n+1 := by
  obtain ⟨p,m,r,e,lo,hp,hr,l,maxr⟩ := take_two (by omega : 1<2*n+1) long
  have first {u : ℕ} (pu : 2≤u) (dv : u∣m) : p≤u := by
    rw [lo]
    exact Nat.minFac_le_of_dvd pu (dv.trans (by rw [e,←mul_assoc];exact dvd_mul_left _ _))
  have small (q : ℕ) (hq : q.Prime) (d : q∣m) : (p*q)^2≤2*n+1 := by
    obtain ⟨u,f⟩ := d
    have hi : 2≤u := by
      by_contra! bad
      rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
      · simp at f
        rw [f] at e
        simp at e
      · rw [f,mul_one,Nat.primeFactorsList_prime hq] at l
        simp at l
    have left := first hi ⟨q,f.trans (mul_comm _ _)⟩
    have right := maxr q hq ⟨u,f⟩
    have bound : p*q≤u*r := Nat.mul_le_mul left right
    rw [e,f,pow_two,show p*(r*(q*u))=p*q*(u*r) by ring]
    exact Nat.mul_le_mul_left _ bound
  have mp : m≠1 := by rintro rfl;simp at l
  have pm := Nat.minFac_prime mp
  have md := Nat.minFac_dvd m
  have low : p^4≤2*n+1 := by
    rw [show p^4=(p*p)^2 by ring]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (first pm.two_le md)) 2).trans
      (small _ pm md)
  refine ⟨p,m,r,e,lo,hp,hr,?_,l,?_⟩
  · rw [lo,st.other_min big eight eq (by rwa [←lo])]
  intro q hq d
  have le := small q hq d
  have v : p*q∣2*n+1 := by rw [e];exact mul_dvd_mul_left p (d.trans (dvd_mul_left _ _))
  have a := st.other_pair big eight eq lo hq v le
  exact ⟨a.1,maxr q hq d,a.2,le⟩

#print axioms other_middle
end ErdosWoods.Three.Benelux.Vieta.Stride
