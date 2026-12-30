import Match.EdgeCubicBounds
import Match.EdgeCubicScale
import Match.Power
import Three.BeneluxTenthWindow

/-!
# Eleventh powers at separate endpoints

At centre X ≥ 2²²⁰⁰⁰, use the 241/67 comparison to get
s⁶⁷ ≤ 2²⁰⁷⁴ X⁴⁰, hence 2¹⁷³ s⁵ ≤ X³. The sizes of the monomials in
the two order-three certificates then contradict the Bézout identities.
Again the left and right cases use u = X and u = −X respectively.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 23000

namespace ErdosWoods.Three
open Benelux.Shared

namespace Edge.Eleven

theorem impossible {u : ℤ} {X s U : ℕ}
    (high : 2^22000 ≤ X) (size : u.natAbs = X)
    (pos : 0 < s) (lim : s^67 ≤ 2^2074*X^40)
    (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^10) : False := by
  have fifth := fifth_bound high lim
  have lo := scale_lower high size pos eq cap
  have big := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 3000 ≤ 22000)).trans high
  have low := modulus_lower (by omega) size eq
  have xp : 0 < X := by omega
  have up : 0 < U := by
    have : 0 < s*X^2 := by positivity
    omega
  have fits (i j : ℕ) (h : 2^173*X^i*s^j ≤ (s*X^2)^3) : Fits u s U i j := by
    have b : 2^167*X^i*s^j ≤ U^3 := by linarith only [h,Nat.pow_le_pow_left low 3]
    have hs : |u| = (X:ℤ) := by rw [← Int.natCast_natAbs, size]
    unfold Fits
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, hs, abs_of_nonneg (by decide : (0:ℤ) ≤ 2),
      abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast b
  have core : Core u s U := fun i j hi hj corner =>
    fits i j (cubic_monomial big lo fifth i j hi hj corner)
  have u₃ : 0 < (U:ℤ)^3 := by positivity
  have hh : 2^3000 ≤ u.natAbs := by rw [size]; exact big
  rcases le_total (s^2) (2^173*X) with small | large
  · exact low_impossible eq cap hh u₃ core
      (fits 2 10 (small_monomial big small 2 10 (by decide)))
      (fits 1 12 (small_monomial big small 1 12 (by decide)))
  · apply high_impossible eq cap hh u₃ core
    · apply fits
      have h₀ := Nat.mul_le_mul_right (X^6*s) large
      have h₁ := Nat.mul_le_mul_left (2^173*X^7) pos
      linarith only [h₀, h₁]
    · apply fits
      linarith only [Nat.mul_le_mul_right (X^6*s) large]

end Edge.Eleven

theorem multiplier_bound_tight {x y s : ℕ} (hx : 2 ≤ x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (gap : 2*(y-x) = x*(x+1)*(x+2)*s) :
    s^67 ≤ 2^2074*(x+1)^40 := by
  have h : s*(x+1)^3 ≤ 3*(y+1) := by
    have b : 2*(x+1)^2 ≤ 3*x*(x+2) := by nlinarith
    have h' := Nat.mul_le_mul_right ((x+1)*s) b
    linarith only [h', gap, Nat.sub_le y x]
  apply le_of_mul_le_mul_right _ (show 0 < (x+1)^201 by positivity)
  calc
    _ = (s*(x+1)^3)^67 := by rw [mul_pow,← pow_mul]
    _ ≤ (3*(y+1))^67 := Nat.pow_le_pow_left h _
    _ = 3^67 * (y+1)^67 := by rw [mul_pow]
    _ ≤ 2^107 * (2^1967*(x+1)^241) := Nat.mul_le_mul (by decide) (match_power_tight same).le
    _ = _ := by rw [← mul_assoc,← pow_add,mul_assoc (2^2074),← pow_add]

theorem endpoint_eleven {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) (high : 2^22000 ≤ x+1) :
    (¬ y ∣ x^11) ∧ (¬ y+2 ∣ (x+2)^11) := by
  have l : x ∣ y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lim := multiplier_bound_tight (by omega) same gap
  have h : (2:ℤ)*y - 2*x = x*((x:ℤ)+1)*(x+2)*s := by
    zify [lt.le] at gap
    linarith only [gap]
  constructor
  · intro d
    obtain ⟨U,e⟩ := l
    have dvd : U ∣ x^10 := by
      rw [e,pow_succ' x 10] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Eleven.impossible (u := (x:ℤ)+1) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
      linarith only [h,e]
    · rw [add_sub_cancel_right]
      exact_mod_cast dvd
    · rw [← Nat.cast_succ,Int.natAbs_natCast]
  · intro d
    obtain ⟨U,e⟩ := r
    have dvd : U ∣ (x+2)^10 := by
      rw [e,pow_succ' (x+2) 10] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.Eleven.impossible (u := -((x:ℤ)+1)) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ)+2 ≠ 0 by omega)
      linarith only [h,e]
    · rw [show -((x:ℤ)+1)-1 = -((x:ℤ)+2) by ring,
        show (-((x:ℤ)+2))^10 = ((x:ℤ)+2)^10 by ring]
      exact_mod_cast dvd
    · rw [Int.natAbs_neg]
      rw [← Nat.cast_succ,Int.natAbs_natCast]

#print axioms endpoint_eleven
end ErdosWoods.Three
