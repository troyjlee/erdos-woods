import Three.BeneluxEightZero

/-! # The exceptional ratio in the center fourteenth-power calculation -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ErdosWoods.Three.Benelux.Dividing.Fourteen

private theorem nonsquare {X z : ℕ} (lo : 2≤z)
    (h : X^2+z*(z^3+z)=z*(z^4+z^2+1)) : False := by
  have l : z^3+z ≤ z^4+z^2 := by
    have a := Nat.mul_le_mul_left (z^3+z) (show 1≤z by omega)
    linarith only [a]
  let n := z^4+z^2-(z^3+z)
  have f : n+(z^3+z)=z^4+z^2 := Nat.sub_add_cancel l
  have d : z∣n := Nat.dvd_sub
    (Nat.dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide)))
    (Nat.dvd_add (dvd_pow_self _ (by decide)) (dvd_refl _))
  have co : (n+1).Coprime z := by
    apply Nat.coprime_of_dvd
    intro p hp hd pv
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (pv.trans d)).mpr hd)
  have e : (n+1)*z=X^2 := by
    linarith only [h,congrArg (fun k => k*z) f]
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e
  have bounds : (8*(z:ℤ)^2-4*z+2)^2 < (8*(r:ℤ))^2 ∧
      (8*(r:ℤ))^2 < (8*(z:ℤ)^2-4*z+3)^2 := by
    zify at f hr lo
    constructor <;> linarith only [f,hr,lo,sq_nonneg (2*(z:ℤ)-3)]
  have a : 0 ≤ 8*(z:ℤ)^2-4*z+2 := by nlinarith [sq_nonneg (4*(z:ℤ)-1)]
  rcases le_or_gt (8*(r:ℤ)) (8*(z:ℤ)^2-4*z+2) with l|l
  · exact bounds.1.not_ge (pow_le_pow_left₀ (by positivity) l 2)
  exact bounds.2.not_ge (pow_le_pow_left₀ (by omega) (by omega) 2)

theorem zero {X V t s : ℕ} (lo : 4≤t) (te : t+2=s) (form : 2*V+t=s*X^2)
    (e : 64*V=t^6) : False := by
  have ev : 2∣t := Nat.prime_two.dvd_of_dvd_pow
    (show 2∣t^6 by rw [←e];exact dvd_mul_of_dvd_left (by decide) V)
  obtain ⟨z,rfl⟩ := ev
  apply nonsquare (X:=X) (z:=z) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<64*(z+1))
  subst s
  linarith only [e,form]

#print axioms zero
end ErdosWoods.Three.Benelux.Dividing.Fourteen
