import Three.BeneluxDividingNine

/-! # The two-adic input to the ninth-power endpoint divisor -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

/-- An odd multiplier cannot give a triple with exactly three factors
of two in the product of the smaller endpoints. -/
theorem sixteen_endpoints {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (m : x+1 ∣ y+1) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) :
    16 ∣ x*(x+2) := by
  have six : x%8=y%8 ∨ x%8=0 ∧ y%8=6 ∨ x%8=6 ∧ y%8=0 :=
    triple_mod_eight hx (hx.trans lt) same
  have xeven : 2 ∣ x := by
    have d : x+1 ∣ y-x := by
      rw [show y-x=y+1-(x+1) by omega]
      exact Nat.dvd_sub m dvd_rfl
    obtain ⟨a,da⟩ := d
    have e : 2*a=x*(x+2)*s := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
      rw [da] at gap
      linarith only [gap]
    have t := Nat.prime_two.dvd_mul.mp (show 2∣x*(x+2)*s by rw [←e];exact dvd_mul_right _ _)
    have := Nat.prime_two.dvd_mul.mp (t.resolve_right (by omega))
    omega
  have zp : 8 ∣ x*(x+2) := by
    rcases (show (4∣x ∧ 2∣x+2) ∨ (2∣x ∧ 4∣x+2) by omega) with h|h
    · exact Nat.mul_dvd_mul h.1 h.2
    exact Nat.mul_dvd_mul h.1 h.2
  have align : 8 ∣ y-x := by
    have h : 8 ∣ 2*(y-x) := by
      rw [gap,show x*(x+1)*(x+2)*s=x*(x+2)*((x+1)*s) by ring]
      exact dvd_mul_of_dvd_left zp _
    omega
  have a : 16 ∣ x*(x+2)*((x+1)*s) := by
    rw [show x*(x+2)*((x+1)*s)=x*(x+1)*(x+2)*s by ring,←gap]
    exact Nat.mul_dvd_mul_left 2 align
  have cp : (16:ℕ).Coprime ((x+1)*s) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ x+1)).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).pow_left 4
  exact cp.dvd_of_dvd_mul_right a

end ErdosWoods.Three.Benelux.Dividing.Nine
