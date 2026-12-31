import Three.BeneluxHighExcess

/-!
# Splitting off the excess and the low prime powers

Write X=PL and Y=XP⁹EW. Then W divides L⁹ and lies strictly below
its ninth-power valuation at each prime of L. Any prime of Y outside X
occurs in full in E, so the splitting itself needs only X ∣ Y.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

variable {X Y a b : ℕ}

theorem tenExcess_iff (xp : 0<X) (yp : 0<Y) :
    tenExcess X Y^b ∣ highPart X Y^a ↔ Y^b ∣ X^(10*b+a) := by
  refine ⟨fun h => (pow_dvd_pow_of_dvd (tenExcess_cap X Y) b).trans ?_,
    tenExcess_le xp yp⟩
  rw [mul_pow,←pow_mul,pow_add,mul_comm]
  exact Nat.mul_dvd_mul (dvd_refl _) (h.trans (pow_dvd_pow_of_dvd (highPart_dvd X Y) _))

theorem highPart_split_of_dvd (xp : 0<X) (yp : 0<Y) (div : X∣Y) :
    let P := highPart X Y
    let E := tenExcess X Y
    let L := X/P
    let W := Y/(X*P^9*E)
    (X*P^9*E)*W=Y ∧ W.Coprime P ∧ E.Coprime L ∧ W∣L^9 ∧
      ∀ p : ℕ, p.Prime → p∣L → W.factorization p < 9*L.factorization p := by
  intro P E L W
  have split : P*L=X := Nat.mul_div_cancel' (highPart_dvd X Y)
  have co : P.Coprime L := highPart_coprime xp Y
  have prod : X*P^9*E*W=Y := Nat.mul_div_cancel' (highPart_excess xp yp div)
  have pos : 0<X*P^9*E*W := prod.symm ▸ yp
  have wd : W∣L^9 := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mul_pos_right pos)
    rw [prod,mul_comm _ E,mul_assoc E,mul_assoc X,←mul_pow,split,←pow_succ']
    exact tenExcess_cap X Y
  have ec : E.Coprime L := by
    apply Nat.coprime_of_dvd
    intro p hp pe pl
    have low := highPart_low xp hp pl
    have v := hp.factorization_pos_of_dvd (tenExcess_pos yp).ne' pe
    rw [tenExcess_factorization xp yp] at v
    omega
  refine ⟨prod,(co.symm.pow_left 9).of_dvd_left wd,ec,wd,?_⟩
  intro p hp pl
  have np : ¬p∣P := fun pp => hp.one_lt.ne' ((co.of_dvd_left pp).eq_one_of_dvd pl)
  have ll : L.factorization p = X.factorization p := by
    rw [←split,Nat.factorization_mul (highPart_pos X Y).ne'
      (Nat.pos_of_mul_pos_left (split.symm ▸ xp)).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd np,zero_add]
  have d : X*W∣Y := by
    rw [←prod]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_refl _)
  have nz := Nat.pos_of_mul_pos_left pos
  have le := (Nat.factorization_le_iff_dvd (Nat.mul_pos xp nz).ne' yp.ne').mpr d p
  rw [Nat.factorization_mul xp.ne' nz.ne',Finsupp.add_apply] at le
  have low : Y.factorization p < 10*X.factorization p := highPart_low xp hp pl
  omega

theorem highPart_split (xp : 0<X) (yp : 0<Y) (div : X∣Y)
    (sub : Y.primeFactors ⊆ X.primeFactors) :
    let P := highPart X Y
    let E := tenExcess X Y
    let L := X/P
    let W := Y/(X*P^9*E)
    (X*P^9*E)*W=Y ∧ W.Coprime P ∧ E.Coprime L ∧ W∣L^9 ∧
      ∀ p : ℕ, p.Prime → p∣L → W.factorization p < 9*L.factorization p := by
  have _ := sub
  exact highPart_split_of_dvd xp yp div

/-- Under support containment, all excess primes come from the selected part. -/
theorem tenExcess_support (xp : 0<X) (yp : 0<Y) (sub : Y.primeFactors ⊆ X.primeFactors) :
    (tenExcess X Y).primeFactors ⊆ (highPart X Y).primeFactors := by
  intro p pe
  obtain ⟨hp,d,ne⟩ := Nat.mem_primeFactors.mp pe
  have high := hp.factorization_pos_of_dvd ne d
  rw [tenExcess_factorization xp yp] at high
  have py := d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left Y (X^10)))
  have px := Nat.dvd_of_mem_primeFactors (sub (Nat.mem_primeFactors.mpr ⟨hp,py,yp.ne'⟩))
  exact Nat.mem_primeFactors.mpr
    ⟨hp,(highPart_prime_iff xp hp).mpr ⟨px,by omega⟩,(highPart_pos X Y).ne'⟩

#print axioms tenExcess_iff
#print axioms highPart_split_of_dvd
#print axioms tenExcess_support

end ErdosWoods.Three.Benelux
