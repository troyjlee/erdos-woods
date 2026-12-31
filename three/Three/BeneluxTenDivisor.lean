import Three.BeneluxTenthNormalized

/-!
# Common prime factors under a strict valuation cap of ten

Write X=Dg with g=gcd(X,B), and b=gcd(D,g). If v_p(V)<9v_p(X)
at every prime of X then each prime of D divides b. Thus Z=bD
retains at least one extra copy of every prime of D. A witness with
3v_p(V)>26v_p(X) contributes p³ to D and p⁴ to Z.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten

variable {p X V B D R N h δ b : ℕ}

def Strict (X V : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q∣X → V.factorization q<9*X.factorization q

theorem support (xp : 0<X) (vp : 0<V) (prod : V*B=X^9)
    (lim : Strict X V) (pr : p.Prime) (px : p∣X)
    (hi : 26*X.factorization p<3*V.factorization p) :
    let g := X.gcd B
    let D := X/g
    let b := D.gcd g
    p^4∣X ∧ p^35∣V ∧ p^3∣D ∧ p∣b ∧ b∣D ∧ b*D∣X ∧
      (∀ q : ℕ, q.Prime → q∣D → q∣b) := by
  let g := X.gcd B
  let D := X/g
  let b := D.gcd g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ xp
  have bp : 0<B := Nat.pos_of_mul_pos_left (prod.symm ▸ (by positivity : 0<X^9))
  have x : D*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dp : 0<D := Nat.pos_of_mul_pos_right (x.symm ▸ xp)
  have vd : V∣D*X^8 := by
    refine Dvd.intro (B/g) ?_
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),prod,
      mul_right_comm D,x,←pow_succ']
  have le := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr vd p
  rw [Nat.factorization_mul dp.ne' (by positivity),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at le
  have low := lim p pr px
  have pd : p^3∣D := (pr.pow_dvd_iff_le_factorization dp.ne').mpr (by omega)
  have all (q : ℕ) (hq : q.Prime) (qd : q∣D) : q∣b := by
    have qx := qd.trans (Dvd.intro g x)
    have strict := lim q hq qx
    have z := congrArg (fun k : ℕ => k.factorization q) prod
    rw [Nat.factorization_mul vp.ne' bp.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at z
    have qb : q∣B := by
      simpa only [pow_one] using (hq.pow_dvd_iff_le_factorization bp.ne').mpr
        (show 1≤B.factorization q by omega)
    exact Nat.dvd_gcd qd (Nat.dvd_gcd qx qb)
  refine ⟨(pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega),
    (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega),pd,
    all p pr ((dvd_pow_self _ (by decide : 3≠0)).trans pd),Nat.gcd_dvd_left _ _,?_,all⟩
  rw [mul_comm]
  exact (Nat.mul_dvd_mul (dvd_refl D) (Nat.gcd_dvd_right D g)).trans (dvd_of_eq x)

theorem supported_power (dp : 0<D) (bp : 0<b) (sm : D<2^15)
    (all : ∀ q : ℕ, q.Prime → q∣D → q∣b) : D∣b^14 := by
  rw [←Nat.factorization_le_iff_dvd dp.ne' (by positivity),Nat.factorization_pow]
  intro q
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : q∈D.primeFactors
  · obtain ⟨pr,qd,_⟩ := Nat.mem_primeFactors.mp h
    have pos := pr.factorization_pos_of_dvd bp.ne' (all q pr qd)
    have hi : D.factorization q<15 := by
      by_contra! bad
      have d := (pr.pow_dvd_iff_le_factorization dp.ne').mpr bad
      exact sm.not_ge ((Nat.pow_le_pow_left pr.two_le _).trans (Nat.le_of_dvd dp d))
    omega
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
  omega

theorem powers (vp : 0<V) (np : 0<N) (form : δ*V+N=h*X^2)
    (prod : V*B=X^9) (dp : 1<D) (dn : D^2∣N) (e : R*V=D*N^4)
    (co : D.Coprime R) (rd : R∣N^4) (nr : N<R) (bd : b∣D) (zx : b*D∣X) :
    V^2∣N^9 ∧ (¬V∣N^4) ∧ (b*D)^2∣N ∧ (b*D)^8<N^3 := by
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have sq : V^2∣N^9 := by
    have f : V^2∣(X^2)^9 := by
      rw [←pow_mul,mul_comm 2,pow_mul]
      exact pow_dvd_pow_of_dvd (Dvd.intro B prod) 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 2≤9)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 9)
  have zd : b*D∣D^2 := by rw [pow_two D];exact Nat.mul_dvd_mul bd (dvd_refl _)
  have cn : (b*D).Coprime R := (co.pow_left 2).of_dvd_left zd
  have zv : (b*D)^2∣V := by
    apply (cn.pow_left 2).dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (zd.trans dn) 2).trans
      (pow_dvd_pow _ (by decide))) _
  have z : (b*D)^2∣N := (Nat.dvd_gcd zv (pow_dvd_pow_of_dvd zx 2)).trans dt
  refine ⟨sq,?_,z,?_⟩
  · intro bad
    have dr : D∣R := by
      apply Nat.dvd_of_mul_dvd_mul_right vp
      rw [e];exact Nat.mul_dvd_mul (dvd_refl _) bad
    exact dp.ne' (co.eq_one_of_dvd dr)
  have q : (b*D)^8*R∣N^4 := (cn.pow_left 8).mul_dvd_of_dvd_of_dvd
    (by rw [show 8=2*4 by decide,pow_mul];exact pow_dvd_pow_of_dvd z _) rd
  have bp := Nat.pos_of_dvd_of_pos bd (by omega)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
  calc
    _ < (b*D)^8*R := Nat.mul_lt_mul_of_pos_left nr (by positivity)
    _ ≤ N^4 := Nat.le_of_dvd (by positivity) q
    _ = _ := by ring

#print axioms support
#print axioms powers
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
