import Match.Power
import Match.EdgeScale
import Three.BeneluxTenthWindow

/-!
# A tenth-power obstruction at each endpoint

For an all-dividing match, neither of the two endpoint divisibilities
by the tenth power can hold when the smaller centre is at least 2⁹⁰⁵.
The proof uses a single quotient at a time, changing the sign of the
centre to treat the right endpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 3000

namespace ErdosWoods.Three
open Benelux.Shared

theorem multiplier_bound {x y s : ℕ} (hx : 2 ≤ x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (gap : 2*(y-x) = x*(x+1)*(x+2)*s) :
    s^5 ≤ 2^155*(x+1)^3 := by
  have h : s*(x+1)^3 ≤ 3*(y+1) := by
    have b : 2*(x+1)^2 ≤ 3*x*(x+2) := by nlinarith
    have h' := Nat.mul_le_mul_right ((x+1)*s) b
    linarith only [h', gap, Nat.sub_le y x]
  apply le_of_mul_le_mul_right _ (show 0 < (x+1)^15 by positivity)
  calc
    _ = (s*(x+1)^3)^5 := by ring
    _ ≤ (3*(y+1))^5 := Nat.pow_le_pow_left h _
    _ = 3^5 * (y+1)^5 := by ring
    _ ≤ 2^8 * (2^147*(x+1)^18) := Nat.mul_le_mul (by decide) (match_power same).le
    _ = _ := by ring

theorem endpoint_ten {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) (high : 2^905 ≤ x+1) :
    (¬ y ∣ x^10) ∧ (¬ y+2 ∣ (x+2)^10) := by
  have l : x ∣ y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lim := multiplier_bound (by omega) same gap
  have h : (2:ℤ)*y - 2*x = x*((x:ℤ)+1)*(x+2)*s := by
    zify [lt.le] at gap
    linarith only [gap]
  constructor
  · intro d
    obtain ⟨U,e⟩ := l
    have dvd : U ∣ x^9 := by
      rw [e,pow_succ' x 9] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.impossible (u := (x:ℤ)+1) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
      linarith only [h,e]
    · rw [add_sub_cancel_right]
      exact_mod_cast dvd
    · rw [← Nat.cast_succ,Int.natAbs_natCast]
  · intro d
    obtain ⟨U,e⟩ := r
    have dvd : U ∣ (x+2)^9 := by
      rw [e,pow_succ' (x+2) 9] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    apply Edge.impossible (u := -((x:ℤ)+1)) (U := U) high _ (by omega) lim
    · zify at e
      apply mul_left_cancel₀ (show (x:ℤ)+2 ≠ 0 by omega)
      linarith only [h,e]
    · rw [show -((x:ℤ)+1)-1 = -((x:ℤ)+2) by ring,
        show (-((x:ℤ)+2))^9 = -((x:ℤ)+2)^9 by ring, dvd_neg]
      exact_mod_cast dvd
    · rw [Int.natAbs_neg]
      rw [← Nat.cast_succ,Int.natAbs_natCast]

#print axioms endpoint_ten
end ErdosWoods.Three
