import Three.BeneluxEightDescent

/-!
# The vanishing coefficient at the center

When the second remainder vanishes we would have
X²=z(z²−z+1). The two factors are coprime, and the second lies
strictly between consecutive squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Eight

private theorem nonsquare {X z : ℕ} (hz : 2≤z) (e : X^2=z*(z^2-z+1)) : False := by
  have zz : z≤z^2 := by nlinarith
  have co : (z^2-z+1).Coprime z := by
    have d : z∣z^2-z := Nat.dvd_sub (dvd_pow_self _ (by decide)) (dvd_refl _)
    apply Nat.coprime_of_dvd
    intro p hp hd pv
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (pv.trans d)).mpr hd)
  rw [mul_comm z] at e
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e.symm
  have l : t<z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have r := Nat.pow_le_pow_left (show t+1≤z by omega) 2
  have h : z^2-z+1 ≤ (z-1)^2 := by
    rw [ht]
    exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' hz
  rw [show v+2-1=v+1 by omega] at h
  linarith only [h,Nat.sub_add_cancel zz,Nat.zero_le v]

theorem zero_case {X u : ℤ} (high : 1000≤X) (up : 72≤u)
    (eq : 8*X^2=u*(u^2-2*u+4)) : False := by
  have ev : 2∣u := by
    have d : 2∣u*(u^2-2*u+4) := ⟨4*X^2,by linarith only [eq]⟩
    rcases Int.prime_two.dvd_mul.mp d with h|h
    · exact h
    have e : 2∣u^2 := by omega
    exact Int.prime_two.dvd_of_dvd_pow e
  obtain ⟨z,rfl⟩ := ev
  have c : X^2=z*(z^2-z+1) := by linarith only [eq]
  have zp : 2 ≤ z := by omega
  apply nonsquare (X:=X.toNat) (z:=z.toNat) (by omega)
  have zz : z.toNat≤z.toNat^2 := by nlinarith [show 2≤z.toNat by omega]
  zify [zz]
  rw [Int.toNat_of_nonneg (by omega : 0≤X),Int.toNat_of_nonneg (by omega : 0≤z)]
  exact c

#print axioms zero_case
end ErdosWoods.Three.Benelux.Dividing.Eight
