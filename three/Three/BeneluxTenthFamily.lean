import Three.BeneluxTenthPower

/-!
# The case of one repeated prime

If the reduced multiplier gap is a prime power times a squarefree
cofactor, the prime power must be smaller than the cube of that
cofactor. When the power is exact its exponent must be positive even.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

theorem dominant_power {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (cap : y+1∣(x+1)^10) (fresh : ¬y+1∣(x+1)^9)
    {p a u : ℕ} (hp : p.Prime) (split : reducedGap s=p^a*u) (free : Squarefree u) :
    p^a < u^3 ∧ (¬p∣u → 0<a ∧ Even a) := by
  obtain ⟨q,pq,qx,_,ev,hi⟩ := middle_filter hx lt same l m r gap cap fresh
  have ex := pq.factorization_pos_of_dvd (by omega : x+1≠0) qx
  have up : 0<u := Nat.pos_of_ne_zero free.ne_zero
  have ap := Nat.pow_pos hp.pos (n:=a)
  have np : 0<reducedGap s := by rw [split];exact Nat.mul_pos ap up
  have q2 : q^2 ∣ reducedGap s := (pq.pow_dvd_iff_le_factorization np.ne').mpr (by omega)
  have e : q=p := by
    by_contra bad
    have cp : q.Coprime p := pq.coprime_iff_not_dvd.mpr
      (fun h => bad ((Nat.prime_dvd_prime_iff_eq pq hp).mp h))
    rw [split] at q2
    have du := (cp.pow 2 a).dvd_of_dvd_mul_left q2
    exact pq.one_lt.ne' (Nat.isUnit_iff.mp (free q (by rw [←sq];exact du)))
  subst q
  constructor
  · have le : a ≤ (reducedGap s).factorization p := (hp.pow_dvd_iff_le_factorization np.ne').mp
      (by rw [split]; exact dvd_mul_right _ _)
    have lower := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos le) 4
    rw [mul_comm 4, pow_mul] at hi
    have h := lower.trans_lt hi
    rw [split,mul_pow,pow_succ (p^a) 3] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · intro nu
    rw [split,Nat.factorization_mul ap.ne' up.ne',Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd nu] at ev
    exact ⟨by omega, ⟨(x+1).factorization p, by omega⟩⟩

#print axioms dominant_power
end ErdosWoods.Three.Benelux.Dividing.Tenth
