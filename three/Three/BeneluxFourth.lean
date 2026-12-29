import Three.BeneluxUnits
import Three.BeneluxDigits
import Three.BeneluxLift
import Three.BeneluxQuartic

/-!
# The fourth-power cap in both divisible columns

The equation x³ − x + 1 = 7^k reduces to a unit equation in a cubic
order. After fixing the exponents modulo 24, a single 5-adic descent
proves k ≤ 1. This rules out the exceptional quotient (D+1)³.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Cubic

private theorem exponent {x : ℤ} {n m k : ℕ}
    (h : (T^24)^n * line x = T^m * P^k) : k ≤ 1 := by
  let i := m % 24
  let j := k % 24
  have hm : T^m = (T^24)^(m/24)*T^i := by
    rw [←pow_mul,←pow_add, Nat.div_add_mod]
  have hk : P^k = (P^24)^(k/24)*P^j := by
    rw [←pow_mul,←pow_add, Nat.div_add_mod]
  rw [hm,hk,mul_mul_mul_comm] at h
  obtain ⟨hj,y,p,hy,hp⟩ := digit (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
  rw [hp,←mul_assoc,mul_right_comm ((T^24)^(m/24)),←pow_add] at h
  have hd := exact_digit hy h
  omega

/-- The only powers of seven represented by x³ − x + 1 are 1 and 7. -/
theorem power_seven {x : ℤ} {k : ℕ} (h : x^3-x+1 = 7^k) : k ≤ 1 := by
  obtain ⟨u,hu,eq⟩ := extract k (line x) ((norm_line x).trans h) (by simp [good,line])
  obtain ⟨n,m,e⟩ := units u hu
  apply exponent (x:=x) (n:=n) (m:=23*n+m)
  rw [eq,←pow_mul,show 24*n = 23*n+n by omega,pow_add,pow_add,
    mul_comm (P^k) u,mul_assoc,←mul_assoc (T^n),e,mul_assoc]

end Cubic
namespace Divisible

/-- The square family is forced if the valuation ratio in either
position is everywhere at most four. -/
theorem fourth_cap {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (d₀ : a ∣ b) (d₁ : a+1 ∣ b+1)
    (cap : b ∣ a^4 ∨ b+1 ∣ (a+1)^4) :
    b+1 = (a+1)^2 ∧ fresh a b = 1 := by
  apply power_cap ha lt left right d₀ d₁
  rcases cap with cap | cap
  · obtain ⟨hd,hb,hb',_⟩ := coordinates lt d₀ d₁
    by_cases eq : index a b = 1
    · have h : b+1 = (a+1)^2 := by rw [hb',eq]; unfold V; ring
      exact Or.inr (h.symm ▸ pow_dvd_pow (a+1) (by decide : (2:ℕ) ≤ 4))
    rw [hb,pow_succ' a 3] at cap
    have big : 1 < index a b := by omega
    rcases fourth_factor ha big (Nat.dvd_of_mul_dvd_mul_left ha cap) with h|h
    · exact Or.inl (by rw [hb,h,pow_succ' a 2])
    rw [hb] at left right
    obtain ⟨k,hk⟩ := quotient_seven ha big left right h
    have hzi : ((index a b:ℤ)+1)^3+1 = ((index a b:ℤ)+1)+7^k := by exact_mod_cast hk
    have small := Cubic.power_seven (x:=(index a b:ℤ)+1) (k:=k) (by linarith only [hzi])
    have lo : 7^k ≤ (7:ℕ) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 7) small
    have high : 9*((index a b)+1) ≤ ((index a b)+1)^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 3 ≤ index a b+1) 2)
    omega
  · exact .inr cap

#print axioms Cubic.power_seven
#print axioms fourth_cap
end Divisible
end ErdosWoods.Three.Benelux
