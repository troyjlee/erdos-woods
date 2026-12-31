import Three.BeneluxHighPart

/-!
# Excess above the tenth power

The quotient removes exactly the valuations covered by X¹⁰. The remaining
exponents are counted in addition to the ninth powers in the center quotient.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

/-- For positive Y, the least positive c such that Y divides cX¹⁰. -/
def tenExcess (X Y : ℕ) : ℕ := Y / Y.gcd (X^10)

variable {X Y a b V : ℕ}

theorem tenExcess_pos (yp : 0<Y) : 0<tenExcess X Y :=
  Nat.div_pos (Nat.gcd_le_left _ yp) (Nat.gcd_pos_of_pos_left _ yp)

theorem tenExcess_cap (X Y : ℕ) : Y ∣ tenExcess X Y * X^10 := by
  have d := Nat.mul_dvd_mul (dvd_refl (tenExcess X Y)) (Nat.gcd_dvd_right Y (X^10))
  rwa [show tenExcess X Y * Y.gcd (X^10) = Y from
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at d

theorem tenExcess_center (xp : 0<X) (v : Y=X*V) :
    tenExcess X Y = V / V.gcd (X^9) := by
  rw [tenExcess,v,show X^10=X*X^9 from pow_succ' X 9,
    Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ xp]

theorem highPart_excess (xp : 0<X) (yp : 0<Y) (div : X∣Y) :
    X*highPart X Y^9*tenExcess X Y ∣ Y := by
  have cap : X*highPart X Y^9 ∣ X^10 := by
    rw [show X^10=X*X^9 from pow_succ' X 9]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd (highPart_dvd X Y) 9)
  have g := Nat.dvd_gcd (highPart_ninth xp yp div) cap
  have d := Nat.mul_dvd_mul g (dvd_refl (tenExcess X Y))
  rwa [show Y.gcd (X^10) * tenExcess X Y = Y from
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at d

theorem tenExcess_factorization (xp : 0<X) (yp : 0<Y) (p : ℕ) :
    (tenExcess X Y).factorization p = Y.factorization p - 10*X.factorization p := by
  rw [tenExcess,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd yp.ne' (pow_ne_zero _ xp.ne'),Finsupp.inf_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem tenExcess_le (xp : 0<X) (yp : 0<Y) (cap : Y^b∣X^(10*b+a)) :
    tenExcess X Y^b ∣ highPart X Y^a := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (tenExcess_pos yp).ne')
    (pow_ne_zero _ (highPart_pos X Y).ne')).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,tenExcess_factorization xp yp,highPart_factorization]
  split
  · have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ yp.ne')
      (pow_ne_zero _ xp.ne')).mpr cap p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,Nat.add_mul,Nat.mul_comm 10 b,Nat.mul_assoc] at h
    rw [Nat.mul_sub]
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero,Nat.mul_zero]

#print axioms tenExcess_cap
#print axioms highPart_excess
#print axioms tenExcess_le

end ErdosWoods.Three.Benelux
