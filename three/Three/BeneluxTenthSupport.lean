import Three.BeneluxTenthFamily

/-!
# Transfer of the squarefree cofactor to the center quotient
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

theorem support {X V s p a u : ℕ} (xp : 0<X) (vp : 0<V) (lo : 2≤s)
    (v : 2*V = 2+s*(X^2-1)) (cap : V ∣ X^9)
    (hp : p.Prime) (split : reducedGap s=p^a*u) (free : Squarefree u) :
    V ∣ p^(9*X.factorization p)*u := by
  have up := free.ne_zero
  have cp := (Nat.factorization_le_iff_dvd vp.ne' (pow_ne_zero 9 xp.ne')).mpr cap
  apply (Nat.factorization_le_iff_dvd vp.ne' (mul_ne_zero
    (pow_ne_zero _ hp.ne_zero) up)).mp
  intro q
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) up, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases eq : q=p
  · subst q
    have le := cp p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    rw [hp.factorization_self]
    omega
  by_cases nz : V.factorization q=0
  · omega
  have qp : q.Prime := (Nat.mem_primeFactors.mp (show q ∈ V.primeFactors by
    rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz)).1
  have qv : q ∣ V := by
    by_contra h
    exact nz (Nat.factorization_eq_zero_of_not_dvd h)
  have qx := qp.dvd_of_dvd_pow (qv.trans cap)
  have f : 2*V+(s-2)=s*X^2 := by
    linarith only [v,Nat.sub_add_cancel lo,congrArg (fun t : ℕ => s*t)
      (Nat.sub_add_cancel (show 1≤X^2 by nlinarith))]
  have transfer (b : ℕ) (b2 : b≤2) (d : q^b∣V) : q^b∣u := by
    have h : q^b ∣ reducedGap s := by
      have dx := (pow_dvd_pow_of_dvd qx b).trans (pow_dvd_pow X b2)
      unfold reducedGap
      split
      next ev =>
        have e : V+(s/2-1)=s/2*X^2 := by
          rw [show s=2*(s/2) by omega,mul_assoc] at f
          omega
        apply (Nat.dvd_add_iff_right d).mpr
        rw [e]
        exact dvd_mul_of_dvd_right dx _
      next =>
        apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
        rw [f]
        exact dvd_mul_of_dvd_right dx _
    rw [split] at h
    have co : q.Coprime p := qp.coprime_iff_not_dvd.mpr
      (fun h => eq ((Nat.prime_dvd_prime_iff_eq qp hp).mp h))
    exact (co.pow b a).dvd_of_dvd_mul_left h
  have le : V.factorization q≤1 := by
    by_contra! bad
    have d := transfer 2 le_rfl ((qp.pow_dvd_iff_le_factorization vp.ne').mpr bad)
    exact qp.one_lt.ne' (Nat.isUnit_iff.mp (free q (by rw [←sq];exact d)))
  have pos := qp.factorization_pos_of_dvd up (by simpa using transfer 1 (by decide) (by simpa using qv))
  omega

/-- The center is bounded independently of the squarefree tail. -/
theorem center_size {X V s p u : ℕ} (xp : 0<X) (vp : 0<V) (lo : 2≤s)
    (v : 2*V = 2+s*(X^2-1)) (cap : V ∣ X^9)
    (hp : p.Prime) (split : reducedGap s=p^(2*X.factorization p)*u)
    (free : Squarefree u) : X^2 ≤ 2*p^(7*X.factorization p) := by
  have up := Nat.pos_of_ne_zero free.ne_zero
  have h := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hp.pos) up)
    (support xp vp lo v cap hp split free)
  have low : p^(2*X.factorization p)*u ≤ s := by
    rw [←split]
    unfold reducedGap
    split <;> omega
  have e : X^2-1 < 2*p^(7*X.factorization p) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^(2*X.factorization p)*u))
    calc
      _ ≤ s*(X^2-1) := Nat.mul_le_mul_right _ low
      _ < 2*V := by omega
      _ ≤ 2*(p^(9*X.factorization p)*u) := Nat.mul_le_mul_left _ h
      _ = _ := by
        rw [show 9*X.factorization p=2*X.factorization p+7*X.factorization p by omega,pow_add]
        ring
  omega

#print axioms center_size
end ErdosWoods.Three.Benelux.Dividing.Tenth
