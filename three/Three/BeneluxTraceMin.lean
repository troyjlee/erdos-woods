import Three.BeneluxTracePower

/-!
# The least prime of the odd trace index

At the fourth-root scale, the least prime cannot supply the
non-square part at a complementary stride. Its square does not
divide the index and its two neighbors have no prime factor at
least as large as itself, except possibly two.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride
variable {z n p q : ℕ} {b : ℤ}

private theorem odd_dvd {u v : ℕ} (o : Odd u) (d : v∣u) : Odd v := by
  obtain ⟨r,e⟩ := d
  rw [e] at o
  exact (Nat.odd_mul.mp o).1

theorem rank_drop {p r : ℕ} (hp : p.Prime) (high : 3≤p) (od : Odd r)
    (h : ¬r.Coprime (p-1) ∨ ¬r.Coprime (p+1)) :
    ∃ u, u.Prime ∧ u∣r ∧ u<p ∧ (u∣p-1 ∨ u∣p+1) := by
  rcases h with h|h
  · obtain ⟨u,hu,a,d⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ⟨u,hu,a,by have := Nat.le_of_dvd (by omega : 0<p-1) d;omega,.inl d⟩
  obtain ⟨u,hu,a,d⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  refine ⟨u,hu,a,?_,.inr d⟩
  have ou := Nat.odd_iff.mp (odd_dvd od a)
  have e := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have := Nat.le_of_dvd (by omega : 0<p+1) d
  by_contra! g
  rw [show u=p by omega] at d
  have one : p∣1 := by simpa using Nat.dvd_sub d (dvd_refl p)
  exact hp.not_dvd_one one

private theorem min_aux (big : 5≤n+1) (hp : p = (2*n+1).minFac) :
    p.Prime ∧ 3≤p ∧ p∣2*n+1 := by
  subst p
  have h := Nat.minFac_prime (show 2*n+1≠1 by omega)
  have d := Nat.minFac_dvd (2*n+1)
  refine ⟨h,?_,d⟩
  have := h.two_le
  by_contra! low
  rw [show (2*n+1).minFac=2 by omega] at d
  omega

private theorem minimum_absent (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) (hp : p = (2*n+1).minFac) (small : p^4≤2*n+1)
    {r : ℕ} (dvd : p*r∣2*n+1) : ¬(p:ℤ)∣deltaU z (r/2) := by
  intro a
  obtain ⟨pr,hi,_⟩ := min_aux big hp
  have rd := (dvd_mul_left r p).trans dvd
  have od := odd_dvd (show Odd (2*n+1) by simp) rd
  have k := Nat.odd_iff.mp od
  have t := deltaU_rank pr hi a
  rw [show 2*(r/2)+1=r by omega] at t
  rcases t with ⟨v,_⟩|other
  · exact st.no_small_square big eight eq pr
      (by rw [pow_two];exact (mul_dvd_mul_left p v).trans dvd) small
  obtain ⟨u,hu,l,lt,_⟩ := rank_drop pr hi od other
  have := Nat.minFac_le_of_dvd hu.two_le (l.trans rd)
  omega

theorem other_min (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) (small : (2*n+1).minFac^4≤2*n+1) :
    (2*n+1).minFac%4=3 := by
  let p := (2*n+1).minFac
  obtain ⟨pr,hi,d⟩ := min_aux big (rfl : p=(2*n+1).minFac)
  have s : p^4 ≤ 2*n+1 := small
  obtain ⟨r,e⟩ := d
  have le : p≤r := by
    apply Nat.le_of_mul_le_mul_left _ pr.pos
    rw [←pow_two,←e]
    exact (Nat.pow_le_pow_right pr.pos (by decide : 2≤4)).trans s
  change p%4=3
  by_contra! bad
  have od := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  obtain ⟨a,h,dv,_,_,t,_⟩ := st.forced big eight eq (e.trans (mul_comm _ _))
    le (by omega) (by omega)
  rw [((Nat.dvd_prime pr).mp dv).resolve_left h.ne'] at t
  exact st.minimum_absent big eight eq (rfl : p=(2*n+1).minFac) small (by rw [e]) t

theorem other_pair (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) (hp : p = (2*n+1).minFac) (hq : q.Prime)
    (dv : p*q∣2*n+1) (le : (p*q)^2≤2*n+1) : p<q ∧ q%8=1 := by
  obtain ⟨pr,hi,_⟩ := min_aux big hp
  have qd := (dvd_mul_left _ _).trans dv
  have pq : p≤q := hp.trans_le (Nat.minFac_le_of_dvd hq.two_le qd)
  have small : p^4≤2*n+1 := by
    rw [show p^4=(p*p)^2 by ring]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left p pq) 2).trans le
  have pe : p%4=3 := by rw [hp] at small ⊢;exact st.other_min big eight eq small
  have lt : p<q := by
    by_contra! h
    exact st.no_small_square big eight eq pr (by rwa [pow_two,show p*p=p*q by rw [show q=p by omega]]) small
  refine ⟨lt,?_⟩
  by_cases md : q%4=1
  · obtain ⟨r,idx⟩ := qd
    have l : q≤r := by
      apply Nat.le_of_mul_le_mul_left _ hq.pos
      rw [←idx,←pow_two]
      exact (Nat.pow_le_pow_left (by nlinarith : q≤p*q) 2).trans le
    exact (st.other_prime big eight eq (idx.trans (mul_comm _ _)) hq l md).1
  have od := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have qe : q%4=3 := by omega
  have res : p*q%4=1 := by rw [Nat.mul_mod,pe,qe]
  obtain ⟨r,e⟩ := dv
  have lo : 5≤p*q := by nlinarith
  have l : p*q≤r := by
    rw [pow_two,e] at le
    exact Nat.le_of_mul_le_mul_left le (by omega)
  obtain ⟨a,h,dt,u,_,t,_⟩ := st.forced big eight eq (e.trans (mul_comm _ _)) l lo res
  have ap : ¬p∣a := by
    intro f
    apply st.minimum_absent big eight eq hp small (r:=r) _
      ((by exact_mod_cast f : (p:ℤ)∣a).trans t)
    rw [e,mul_right_comm]
    exact dvd_mul_right _ _
  have aq := (pr.coprime_iff_not_dvd.mpr ap).symm.dvd_of_dvd_mul_left dt
  exact (((Nat.dvd_prime hq).mp aq).resolve_left h.ne').symm ▸ u

#print axioms other_pair
end ErdosWoods.Three.Benelux.Vieta.Stride
