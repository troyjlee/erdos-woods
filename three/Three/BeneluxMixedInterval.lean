import Three.BeneluxDependent
import Three.BeneluxMixedRange

/-! # Bounding both ends of the crossed fourth-power interval -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Divisible

theorem crossed_fourth_interval {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (cap : (a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) :
    a^3 < b^2 ∧ b+1 < (a+1)^3 := by
  refine ⟨crossed_fourth_growth ha lt right cap,?_⟩
  rcases cap with ⟨d,⟨q,hq⟩⟩ | ⟨d,⟨q,hq⟩⟩
  · have ge : 0 < q := Nat.pos_of_dvd_of_pos
      ((dvd_mul_left q _).trans hq.symm.dvd) (by positivity)
    have high : (a+1)^2 < (a+1)^3 :=
      Nat.pow_lt_pow_right (by omega) (by decide)
    have dep {k : ℕ} (eq : (a+1)^k = b+1) : b+1 < (a+1)^3 := by
      have he : (a+1)^k = (b+1)^1 := by rw [pow_one,eq]
      have hit := dependent_classification ha lt left.symm.subset right.symm.subset
        (by decide : 1 < 2) (.inr (by decide)) he
      rw [hit.1]
      exact high
    by_cases u : q = 1
    · rw [u,mul_one] at hq
      exact dep hq
    have h₁ : a+1 ≡ 1 [MOD a] := Nat.add_mod_left _ _
    have h₂ : b+1 ≡ 1 [MOD a] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr d).add_right 1
    have eq := (h₂.mul_right q).symm.trans (hq ▸ h₁.pow 4)
    rw [one_mul,one_pow] at eq
    have := Nat.le_of_dvd (by omega : 0 < q-1) ((Nat.modEq_iff_dvd' ge).mp eq.symm)
    have low : b+1 ≤ (a+1)^3 := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < a+1)
      rw [←pow_succ,hq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact low.lt_or_eq.elim id fun h => dep h.symm
  · have unit : a^4 ≡ 1 [MOD a+1] := by
      have h : a^2 ≡ 1 [MOD a+1] := by
        change a^2 % (a+1) = 1 % (a+1)
        rw [← Nat.add_mod_right (a^2), show a^2+(a+1) = 1+(a+1)*a by ring,
          Nat.add_mul_mod_self_left]
      simpa only [←pow_mul,one_pow] using h.pow 2
    have hit : a+1 ∣ a^4 + q := by
      rw [hq,show b*q+q=(b+1)*q by ring]
      exact dvd_mul_of_dvd_left d _
    have ql := Nat.le_of_dvd (by omega : 0 < 1+q)
      (((unit.add_right q).dvd_iff (dvd_refl _)).mp hit)
    have low : b ≤ a^3 := by
      apply Nat.le_of_mul_le_mul_right _ ha
      rw [←pow_succ,hq]
      exact Nat.mul_le_mul_left _ (by omega)
    nlinarith [sq_nonneg a]

#print axioms crossed_fourth_interval
end ErdosWoods.Three.Benelux.Divisible
