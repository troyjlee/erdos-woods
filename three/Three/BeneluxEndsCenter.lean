import Three.BeneluxEndsPolynomials
import Three.BeneluxRecipCentre

/-!
# The center prevents vanishing of the other cubic

A center prime p growing by a factor greater than three in multiplicity
forces X² and s−2 to be multiples of p². Vanishing would then force
p² to divide 143440 = 2⁴ · 5 · 11 · 163. The remaining possibility
p = 2 fails modulo 32.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem prime_two {p : ℕ} (hp : p.Prime) (d : p^2∣143440) : p=2 := by
  have u := (dvd_pow_self _ (by decide : 2≠0)).trans d
  rw [show 143440=2^4*5*11*163 by decide] at u
  simp only [hp.dvd_mul] at u
  rcases u with ((h|h)|h)|h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h] at d
    exact (by decide : ¬5^2∣143440) d |>.elim
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h] at d
    exact (by decide : ¬11^2∣143440) d |>.elim
  rw [(Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 163)).mp h] at d
  exact (by decide : ¬163^2∣143440) d |>.elim

private theorem prime_test {Z s : ℤ} {p : ℕ} (hp : p.Prime)
    (z : (p:ℤ)^2 ∣ Z) (t : (p:ℤ)^2 ∣ s-2) : hn Z s ≠ 0 := by
  intro h
  have dvd : (p:ℤ)^2 ∣ 143440 := by
    have e : (143440:ℤ) =
        Z*(-44256-384*Z+16*Z^2-s*(137280+27456*Z)+59884*s^2-80*s^3)
        +(s-2)*(80*s^2+1396*s+13528) := by
      unfold hn at h
      linarith only [h]
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left z _) (dvd_mul_of_dvd_left t _)
  have q := prime_two hp (by exact_mod_cast dvd)
  subst p
  obtain ⟨a,ha⟩ := z
  obtain ⟨b,hb⟩ := t
  unfold hn at h
  rw [ha,show s=2+4*b by omega] at h
  ring_nf at h
  omega

/-- A common square modulus for specializing the endpoint polynomials. -/
theorem center_square_prime {X Y V s : ℕ} (xp : 1000≤X) (lo : 1155≤s)
    (same : X.primeFactors=Y.primeFactors) (mid : Y=X*V)
    (eq : 2*V=2+s*(X^2-1)) :
    ∃ p : ℕ, p.Prime ∧ p∣X ∧ p^2∣V ∧ (p:ℤ)^2 ∣ (X:ℤ)^2 ∧ (p:ℤ)^2 ∣ (s:ℤ)-2 := by
  have big := Nat.pow_le_pow_left xp 2
  have v : X^2 < V := by
    have := Nat.mul_le_mul_right (X^2-1) lo
    omega
  have y : X^3<Y := by
    rw [mid,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left v (by omega)
  have yp : 0<Y := by omega
  obtain ⟨p,hp,d,up⟩ := Shared.high_factor (by omega) yp same
    (show ¬Y∣X^3 from fun h => y.not_ge (Nat.le_of_dvd (by positivity) h))
  have pv : p^2 ∣ V := by
    have vn : V≠0 := by omega
    rw [hp.pow_dvd_iff_le_factorization vn]
    rw [mid,Nat.factorization_mul (by omega) vn,Finsupp.add_apply] at up
    have := hp.factorization_pos_of_dvd (by omega) d
    omega
  have dz := pow_dvd_pow_of_dvd d 2
  have ds : p^2 ∣ s-2 := by
    have f : 2*V+(s-2)=s*X^2 := by
      have g : s*X^2=s*(X^2-1)+s := by rw [← Nat.mul_add_one,Nat.sub_add_cancel (by omega)]
      omega
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pv 2)).mpr
    rw [f]
    exact dvd_mul_of_dvd_right dz _
  refine ⟨p,hp,d,pv,by exact_mod_cast dz,?_⟩
  rw [show (s:ℤ)-2=↑(s-2:ℕ) by omega]
  exact_mod_cast ds

theorem h_nonzero {X Y V s : ℕ} (xp : 1000≤X) (lo : 1155≤s)
    (same : X.primeFactors=Y.primeFactors) (mid : Y=X*V)
    (eq : 2*V=2+s*(X^2-1)) : hn ((X:ℤ)^2) s ≠ 0 := by
  obtain ⟨_,hp,_,_,dz,ds⟩ := center_square_prime xp lo same mid eq
  exact prime_test hp dz ds

#print axioms h_nonzero
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
