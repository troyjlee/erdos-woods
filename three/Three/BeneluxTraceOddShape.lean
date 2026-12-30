import Three.BeneluxTraceEvenShape

/-!
# Odd indices have at most three prime factors

Every prime at or below the square root must be 3 modulo 4. Two
such primes together give a factor 1 modulo 4. Applying the same
approximation to their product bounds the remaining cofactor.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride
open ErdosWoods.Three.Benelux.Vieta.Taylor
variable {z m : ℕ} (st : Stride z m)

private theorem factor {u : ℕ} (lo : 1<u) (bad : ¬u.Prime) :
    ∃ p v : ℕ, p.Prime ∧ 1<v ∧ p ≤ v ∧ u=p*v ∧
      ∀ w, 2≤w → w∣v → p≤w := by
  obtain ⟨v,e⟩ := Nat.minFac_dvd u
  have b := Nat.minFac_sq_le_self (by omega : 0<u) bad
  have hp := Nat.minFac_prime lo.ne'
  have l : u.minFac≤v := by
    rw [sq] at b
    exact Nat.le_of_mul_le_mul_left (b.trans_eq e) hp.pos
  refine ⟨_,v,hp,lt_of_lt_of_le hp.one_lt l,l,e,fun w hw dv => ?_⟩
  exact Nat.minFac_le_of_dvd hw (dv.trans ⟨u.minFac,e.trans (mul_comm _ _)⟩)

include st

theorem all_minus {d r : ℕ} (de : m=r*(2*d+1)) :
    ∃ u : ℤ, U (traceU z r-2) (d+1)-U (traceU z r-2) d=u^2 := by
  have rp : 0<r := by
    by_contra! b
    rw [show r=0 by omega,zero_mul] at de
    exact st.mp.ne' de
  have ev := st.ev.trans (trace_dvd z r)
  have g := trace_grows st.pos r rp
  apply (U.split (by have := st.pos;omega : 0<traceU z r-2) (by omega)
    (st.change de (by simp))).1
  intro p hp dv
  have f := st.support hp (dv.trans (show 2*d+1∣m by rw [de];exact dvd_mul_left _ _))
  exact (by exact_mod_cast f : (p:ℤ)∣z).trans (trace_dvd z r)

theorem general_stride {d r : ℕ} (de : m=r*(4*d+1)) (dp : 0<d) :
    z^r < 5*(d+1)*den d := by
  by_contra! cost
  have rp : 0<r := by
    have := st.mp
    by_contra! bad
    rw [show r=0 by omega,zero_mul] at de;omega
  obtain ⟨u,h⟩ := st.all_minus (d:=2*d) (r:=r) (by rwa [show 2*(2*d)+1=4*d+1 by omega])
  exact no_simple (a:=1) (y:=u) st.toIndexTest.high (by have := st.ev;omega) (.inl rfl)
    dp rp (by simpa) (by simpa using h)

theorem short_pair {k r : ℕ} (de : m=r*k) (odd : k%4=1)
    (lo : 5≤k) (hi : k≤z^2) : r < 2*(k/4)+3 := by
  let d := k/4
  have b : k=4*d+1 := by dsimp [d];omega
  have q := st.general_stride (d:=d) (r:=r) (by rwa [←b]) (by omega)
  have zh := st.high
  have cost : 5*(d+1) ≤ z^3 := by
    have w : 2*z^2≤z^3 := by rw [show z^3=z*z^2 by ring];exact Nat.mul_le_mul_right _ (by omega)
    omega
  by_contra! h
  exact q.not_ge (budget (g:=2) zh cost (by omega) (by omega))

theorem odd_shape (big : 1<m) (odd : Odd m) :
    m.Prime ∨
    (∃ p q : ℕ, m=p*q ∧ p.Prime ∧ q.Prime ∧ p≤q ∧ p%4=3) ∨
    (∃ p q r : ℕ, m=p*q*r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧
      p%4=3 ∧ q%4=3 ∧ r < 2*(p*q/4)+3) := by
  by_cases pr : m.Prime
  · exact .inl pr
  right
  have sm {p : ℕ} (hp : p.Prime) (dv : p∣m) (le : p^2≤m) : p%4=3 := by
    have e : p≠2 := by
      rintro rfl
      have := Nat.odd_iff.mp odd
      omega
    have f := Nat.odd_iff.mp (hp.odd_of_ne_two e)
    have n : p%4≠1 := fun h => le.not_gt (st.no_small hp dv h)
    omega
  obtain ⟨p,v,hp,lo,pv,fv,mv⟩ := factor big pr
  have pd : p∣m := ⟨v,fv⟩
  have a := sm hp pd (by rw [fv,sq];exact Nat.mul_le_mul_left _ pv)
  by_cases qv : v.Prime
  · exact .inl ⟨p,v,fv,hp,qv,pv,a⟩
  right
  obtain ⟨q,r,hq,hr,qr,fr,mr⟩ := factor lo qv
  have qv' : q∣v := ⟨r,fr⟩
  have dv : v∣m := ⟨p,fv.trans (mul_comm _ _)⟩
  have qd := qv'.trans dv
  have b := sm hq qd (le_trans (by rw [fr,sq];exact Nat.mul_le_mul_left _ qr)
    (Nat.le_of_dvd st.mp dv))
  have pq := mv q hq.two_le qv'
  have eq : m=p*q*r := by rw [fv,fr,mul_assoc]
  have co : (p*q)%4=1 := by rw [Nat.mul_mod,a,b]
  have zpos := st.high
  have zl : p*q ≤ z^2 := by
    rw [sq];exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) (st.support hp pd))
      (Nat.le_of_dvd (by omega) (st.support hq qd))
  have size := st.short_pair (eq.trans (mul_comm _ _)) co
    (by nlinarith [show 3≤p by omega,show 3≤q by omega]) zl
  refine ⟨p,q,r,eq,hp,hq,?_,pq,qr,a,b,size⟩
  by_contra rc
  have low := Nat.minFac_sq_le_self (by omega : 0<r) rc
  have high := mr _ (Nat.minFac_prime hr.ne').two_le (Nat.minFac_dvd r)
  have t : p*q ≤ r := le_trans (by rw [sq];exact Nat.mul_le_mul (by omega) high) low
  have : 5≤p*q := by nlinarith [show 3≤p by omega,show 3≤q by omega]
  omega

#print axioms odd_shape
end ErdosWoods.Three.Benelux.Vieta.Stride
