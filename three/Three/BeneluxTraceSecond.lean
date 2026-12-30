import Three.BeneluxTraceMiddle

/-!
# A gap between the first two primes of the second index

For 2n+1 = p v, choose p least and q the least prime of v. When
q is below the fourth root, the sharing at q must be with a smaller
prime of the index. This is p, so p divides q−1 or q+1. The two
residue conditions force q ≥ 6p−1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride

private theorem large_gap {p q : ℕ} (hq : 2≤q) (a : p%4=3)
    (b : q%8=1) (d : p∣q-1 ∨ p∣q+1) : 6*p≤q+1 := by
  have o := Nat.odd_iff.mpr (show p%2=1 by omega)
  rcases d with d|d
  · have j : 8*p∣q-1 := (o.coprime_two_left.pow_left 3).mul_dvd_of_dvd_of_dvd (by omega) d
    have := Nat.le_of_dvd (by omega : 0<q-1) j
    omega
  obtain ⟨k,e⟩ := d
  have l : 6≤k := by
    by_contra! bad
    interval_cases k <;> omega
  rw [e,mul_comm 6]
  exact Nat.mul_le_mul_left _ l

theorem other_second {z n p q v : ℕ} {b : ℤ} (st : Stride z (n+1))
    (big : 5≤n+1) (eight : ¬8∣n+1) (eq : U z (n+1)-U z n=b^2)
    (idx : 2*n+1=p*v) (first : p=(2*n+1).minFac) (second : q=v.minFac)
    (high : 1<v) (small : q^4≤2*n+1) :
    p%4=3 ∧ p<q ∧ q%8=1 ∧ (p∣q-1 ∨ p∣q+1) ∧ 6*p≤q+1 := by
  have hp : p.Prime := first.symm ▸ Nat.minFac_prime (by omega : 2*n+1≠1)
  have hq : q.Prime := second.symm ▸ Nat.minFac_prime high.ne'
  have qv : q∣v := second.symm ▸ Nat.minFac_dvd v
  have qd := qv.trans (show v∣2*n+1 from ⟨p,idx.trans (mul_comm _ _)⟩)
  have pq := first.trans_le (Nat.minFac_le_of_dvd hq.two_le qd)
  have pf : p^4≤2*n+1 := (Nat.pow_le_pow_left pq 4).trans small
  have a : p%4=3 := first.symm ▸ st.other_min big eight eq (by rwa [←first])
  have le : (p*q)^2≤2*n+1 := by
    rw [show q^4=(q*q)^2 by ring] at small
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right q pq) 2).trans small
  have dv : p*q∣2*n+1 := by rw [idx];exact mul_dvd_mul_left _ qv
  have e := st.other_pair big eight eq first hq dv le
  obtain ⟨r,rd⟩ := qd
  have low : q≤r := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    rw [←rd,←pow_two]
    exact (Nat.pow_le_pow_right hq.pos (by decide : 2≤4)).trans small
  have m := (st.other_prime big eight eq (rd.trans (mul_comm _ _)) hq low
    (by have := e.2;omega)).2
  have aux : p∣q-1 ∨ p∣q+1 := by
    rcases m with ⟨l,_⟩|l
    · have d : q^2∣2*n+1 := by rw [rd,pow_two];exact mul_dvd_mul_left _ l
      exact (st.no_small_square big eight eq hq d small).elim
    have o : Odd r := (Nat.odd_mul.mp (by rw [←rd];simp : Odd (q*r))).2
    obtain ⟨u,hu,ud,lt,hit⟩ := rank_drop hq (by have := hp.two_le;omega) o l
    have nd : u∣2*n+1 := by rw [rd];exact ud.trans (dvd_mul_left _ _)
    rw [idx] at nd
    rcases hu.dvd_mul.mp nd with up|uv
    · exact (Nat.prime_dvd_prime_iff_eq hu hp).mp up ▸ hit
    exact (lt.not_ge (second.trans_le (Nat.minFac_le_of_dvd hu.two_le uv))).elim
  exact ⟨a,e.1,e.2,aux,large_gap hq.two_le a e.2 aux⟩

private theorem lower_prod {m q : ℕ} (h : ∀ p ∈ m.primeFactorsList, q≤p) :
    q^m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
  generalize m.primeFactorsList = l at *
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h _ List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem other_long {z n : ℕ} {b : ℤ} (st : Stride z (n+1))
    (big : 5≤n+1) (eight : ¬8∣n+1) (eq : U z (n+1)-U z n=b^2)
    (long : 5≤(2*n+1).primeFactorsList.length) :
    ∃ p q v : ℕ, 2*n+1=p*v ∧ p=(2*n+1).minFac ∧ q=v.minFac ∧
      p%4=3 ∧ p<q ∧ q%8=1 ∧ (p∣q-1 ∨ p∣q+1) ∧ 6*p≤q+1 ∧
      p*(6*p-1)^4 ≤ 2*n+1 := by
  let p := (2*n+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v,idx⟩ := Nat.minFac_dvd (2*n+1)
  change 2*n+1=p*v at idx
  have vp : v≠0 := by rintro rfl;simp at idx
  have l : 4≤v.primeFactorsList.length := by
    have u := long.trans_eq (congrArg (fun i => i.primeFactorsList.length) idx)
    change 5≤(p*v).primeFactorsList.length at u
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero vp).length_eq,List.length_append,
      Nat.primeFactorsList_prime hp,List.length_singleton] at u
    omega
  have high : 1<v := by
    by_contra! h
    rw [show v=1 by omega] at l
    simp at l
  let q := v.minFac
  have hq : q.Prime := Nat.minFac_prime high.ne'
  have prod : q^4≤v := by
    have u := lower_prod (m:=v) (q:=q) (by
      intro t ht
      obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList vp).mp ht
      exact Nat.minFac_le_of_dvd pr.two_le d)
    rw [Nat.prod_primeFactorsList vp] at u
    exact (Nat.pow_le_pow_right hq.pos l).trans u
  have small : q^4≤2*n+1 := prod.trans (Nat.le_of_dvd (by omega) ⟨p,idx.trans (mul_comm _ _)⟩)
  obtain ⟨a,c,d,e,f⟩ := st.other_second big eight eq idx
    (rfl : p=(2*n+1).minFac) (rfl : q=v.minFac) high small
  refine ⟨p,q,v,idx,rfl,rfl,a,c,d,e,f,?_⟩
  rw [idx]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 6*p-1≤q) 4).trans prod)

#print axioms other_long
end ErdosWoods.Three.Benelux.Vieta.Stride
