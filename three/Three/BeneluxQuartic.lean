import Three.BeneluxPowers

/-!
# Reduction of the fourth-power cap to a cubic equation
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Divisible

/-- The first quotient divides both a³ and (D+1)³.
Unless it is a², it is exactly (D+1)³. -/
theorem fourth_factor {a D : ℕ} (ha : 0 < a) (hd : 1 < D)
    (div : U a D ∣ a^3) : U a D = a^2 ∨ U a D = (D+1)^3 := by
  have div' : U a D ∣ (D+1)^3 := by
    have h : U a D ∣ (a*D)^3 + (D+1)^3 := by
      rw [show U a D = a*D+(D+1) by unfold U; ring]
      have eq : (a*D)^3+(D+1)^3 + (a*D+(D+1))*(a*D*(D+1)) =
          (a*D+(D+1))*((a*D)^2+(D+1)^2) := by ring
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr (eq ▸ dvd_mul_right _ _)
    rw [mul_pow] at h
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left div _)).mpr h
  have hle : U a D ≤ a^2 := by
    obtain ⟨w, hw⟩ := div
    have e : a+1 ∣ w+1 := by
      have hit : a+1 ∣ a^3+1 := by
        apply (Nat.dvd_add_iff_left (dvd_mul_right (a+1) a)).mpr
        rw [show a^3+1+(a+1)*a = (a+1)*(a^2+1) by ring]
        exact dvd_mul_right _ _
      rw [hw,show U a D * w + 1 = w+1+(a+1)*(D*w) by unfold U; ring] at hit
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hit
    have aw : a ≤ w := by have := Nat.le_of_dvd (Nat.succ_pos w) e; omega
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [← pow_succ, hw]
    exact Nat.mul_le_mul_left _ aw
  rcases hle.eq_or_lt with e | h
  · exact .inl e
  right
  have hl : (D+1)^2 < U a D := by
    unfold U at *
    have hd' : D+1 < a := by
      by_contra! ge
      nlinarith [Nat.mul_le_mul_left (a+1) ge]
    nlinarith [Nat.mul_le_mul_right D hd']
  obtain ⟨q,hq⟩ := div'
  have hmod : q ≡ 1 [MOD D] := by
    have h1 : D+1 ≡ 1 [MOD D] := Nat.add_mod_left _ _
    have h2 : U a D ≡ 1 [MOD D] := Nat.add_mul_mod_self_right _ _ _
    have eq := (h2.mul_right q).symm.trans (hq ▸ h1.pow 3)
    simpa only [one_mul,one_pow] using eq
  have small : q < D+1 := by
    by_contra! ge
    have bad := Nat.mul_lt_mul_of_lt_of_le hl ge (by omega)
    rw [←pow_succ,hq] at bad
    exact lt_irrefl _ bad
  have pos : 0 < q := Nat.pos_of_dvd_of_pos
    ((dvd_mul_left q (U a D)).trans hq.symm.dvd) (by positivity)
  have e : q = 1 := by
    have dv := (Nat.modEq_iff_dvd' pos).mp hmod.symm
    by_contra! ne
    have := Nat.le_of_dvd (by omega : 0 < q-1) dv
    omega
  simpa [e] using hq.symm

/-- Only a power of seven can occur at the other quotient. -/
theorem quotient_seven {a D : ℕ} (ha : 0 < a) (hd : 1 < D)
    (left : a.primeFactors = (a*U a D).primeFactors)
    (right : (a+1).primeFactors = (a*U a D+1).primeFactors)
    (eq : U a D = (D+1)^3) :
    ∃ k : ℕ, (D+1)^3+1 = (D+1) + 7^k := by
  obtain ⟨_,sup⟩ := (support_iff ha (by omega : 0 < D)).mp ⟨left,right⟩
  have pos : 0 < V a D := Nat.add_pos_left Nat.one_pos _
  have h := (primitive a D).1.trans eq
  have e : V a D = 7+(D-1)*(D^2+4*D+6) := by
    rw [Nat.sub_mul, one_mul,← Nat.add_sub_assoc
      (Nat.le_mul_of_pos_left _ (by omega : 0 < D))]
    have eq' := Nat.le_mul_of_pos_left (D^2+4*D+6) (by omega : 0 < D)
    have aux : V a D + (D^2+4*D+6) = 7+D*(D^2+4*D+6) := by nlinarith only [h]
    omega
  have hv := Nat.eq_prime_pow_of_unique_prime_dvd (p:=7) pos.ne' (by
    intro p hp dv
    have pd : p ∣ D-1 := (Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp,dv,pos.ne'⟩)).trans sup
    rw [e] at dv
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left pd _)).mpr dv))
  exact ⟨_,by rw [← hv, ← h]; omega⟩

end ErdosWoods.Three.Benelux.Divisible
