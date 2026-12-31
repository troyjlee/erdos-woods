import Three.BeneluxTenthNormalized

/-!
# Arithmetic constraints at a center ratio of 29/3

If V³ divides X²⁶ then D³ divides N, hence D⁴<N. A witness
above 48/5 with valuations outside (3,29) and (6,58) forces
p⁸ ∣ X, p⁶⁹ ∣ V and p⁵ ∣ D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Third

variable {X V B N h δ D R : ℕ}

theorem power_gap (form : δ*V+N=h*X^2) (np : 0<N) (cap : V^3∣X^26)
    (e : R*V=D*N^4) (co : D.Coprime R) (rd : R∣N^4) (nr : N<R) (dp : 1<D) :
    V^2∣N^9 ∧ (¬V∣N^4) ∧ D^3∣N ∧ D^4<N := by
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^6∣N^26 := by
    have f : V^6∣(X^2)^26 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 6=3*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 6≤26)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 26)
  have dn : D^6∣N^2 := by
    apply (co.pow 6 6).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^24)
    rw [show D^6*N^24=(D*N^4)^6 by ring,←e,mul_pow,
      mul_assoc (R^6),←pow_add,show 2+24=26 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have d : D^3∣N := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←pow_mul];exact dn
  refine ⟨?_,?_,d,?_⟩
  · apply (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
    rw [←pow_mul,←pow_mul]
    exact vd.trans (pow_dvd_pow _ (by decide))
  · intro bad
    have vp : 0<V := Nat.pos_of_mul_pos_left (e.symm ▸ (by positivity : 0<D*N^4))
    have dr : D∣R := by
      apply Nat.dvd_of_mul_dvd_mul_right vp
      rw [e]
      exact Nat.mul_dvd_mul (dvd_refl _) bad
    exact dp.ne' (co.eq_one_of_dvd dr)
  · have q : D^12*R∣N^4 := (co.pow_left 12).mul_dvd_of_dvd_of_dvd
      (by rw [show 12=3*4 by decide,pow_mul];exact pow_dvd_pow_of_dvd d 4) rd
    have p : (D^4)^3<N^3 := by
      rw [←pow_mul,show 4*3=12 by decide]
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
      calc
        D^12*N < D^12*R := Nat.mul_lt_mul_of_pos_left nr (by positivity)
        _ ≤ N^4 := Nat.le_of_dvd (by positivity) q
        _ = _ := by ring
    by_contra! bad
    exact p.not_ge (Nat.pow_le_pow_left bad 3)

theorem witness {p : ℕ} (pr : p.Prime) (xp : 0<X) (vp : 0<V) (prod : V*B=X^9)
    (cap : V^3∣X^26) (hi : 43*X.factorization p<5*V.factorization p)
    (ne₃ : X.factorization p=3 → V.factorization p≠26)
    (ne₆ : X.factorization p=6 → V.factorization p≠52) :
    p^7∣X ∧ p^60∣V ∧ p^5∣X/X.gcd B := by
  have upper := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at upper
  have ee : 8≤X.factorization p := by
    by_contra! low
    have cases : X.factorization p=0 ∨
        X.factorization p=1 ∨
        X.factorization p=2 ∨
        X.factorization p=3 ∨
        X.factorization p=4 ∨
        X.factorization p=5 ∨
        X.factorization p=6 ∨
        X.factorization p=7 := by omega
    rcases cases with h|h|h|h|h|h|h|h <;> omega
  have px : p^7∣X := (pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega)
  have pv : p^60∣V := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  refine ⟨px,pv,?_⟩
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
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Third
