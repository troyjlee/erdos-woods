import Three.BeneluxFifthHeight

/-!
# Prime powers forced by simultaneous lower and upper valuation bounds

From 60e < 7f and 5f ≤ 43e we get e≥5, f≥43 and f≥8e+3.
Also D¹⁰ ∣ N³, which can be combined with R ∣ N⁴ after taking
the two divisibilities to a common power of N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth

variable {X V B N h δ D R : ℕ}

theorem power_gap (form : δ*V+N=h*X^2) (np : 0<N) (cap : V^5∣X^43)
    (e : R*V=D*N^4) (co : D.Coprime R) (rd : R∣N^4) (dp : 1<D) :
    V^2∣N^9 ∧ (¬V∣N^4) ∧ D^3∣N ∧ D^40*R^3≤N^12 := by
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^10∣N^43 := by
    have f : V^10∣(X^2)^43 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 10=5*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 10≤43)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 43)
  have dn : D^10∣N^3 := by
    apply (co.pow 10 10).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^40)
    rw [show D^10*N^40=(D*N^4)^10 by ring,←e,mul_pow,
      mul_assoc (R^10),←pow_add,show 3+40=43 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp
    rw [←pow_mul,←pow_mul]
    exact vd.trans (pow_dvd_pow _ (by decide))
  · intro bad
    have vp : 0<V := Nat.pos_of_mul_pos_left (e.symm ▸ (by positivity : 0<D*N^4))
    have dr : D∣R := by
      apply Nat.dvd_of_mul_dvd_mul_right vp
      rw [e]
      exact Nat.mul_dvd_mul (dvd_refl _) bad
    exact dp.ne' (co.eq_one_of_dvd dr)
  · apply (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [←pow_mul]
    exact (pow_dvd_pow D (by decide : 3*3≤10)).trans dn
  · apply Nat.le_of_dvd (by positivity : 0<N^12)
    apply (co.pow 40 3).mul_dvd_of_dvd_of_dvd
    · rw [show 40=10*4 by decide,pow_mul,show 12=3*4 by decide,pow_mul N]
      exact pow_dvd_pow_of_dvd dn _
    · rw [show 12=4*3 by decide,pow_mul N]
      exact pow_dvd_pow_of_dvd rd _

theorem witness (xp : 0<X) (vp : 0<V) (prod : V*B=X^9)
    (fresh : ¬V^7∣X^60) (cap : V^5∣X^43) :
    ∃ p : ℕ, p.Prime ∧ p^5∣X ∧ p^43∣V ∧ p^3∣X/X.gcd B := by
  rw [←Nat.factorization_le_iff_dvd (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow] at fresh
  have bad : ∃ p : ℕ, 60*X.factorization p<7*V.factorization p := by
    by_contra! all
    apply fresh;intro p
    simpa only [Finsupp.smul_apply,smul_eq_mul] using all p
  obtain ⟨p,more⟩ := bad
  have mem : p∈V.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have pr := Nat.prime_of_mem_primeFactors mem
  have upper := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at upper
  have px : p^5∣X := (pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega)
  have pv : p^43∣V := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  refine ⟨p,pr,px,pv,?_⟩
  let D := X/X.gcd B
  have gp := Nat.gcd_pos_of_pos_left B xp
  have x : D*X.gcd B=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dp : 0<D := Nat.pos_of_mul_pos_right (x.symm ▸ xp)
  have vd : V∣D*X^8 := by
    refine Dvd.intro (B/X.gcd B) ?_
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),prod,
      mul_right_comm D,x,←pow_succ']
  have le := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr vd p
  rw [Nat.factorization_mul dp.ne' (by positivity),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at le
  exact (pr.pow_dvd_iff_le_factorization dp.ne').mpr (by omega)

#print axioms power_gap
#print axioms witness
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
