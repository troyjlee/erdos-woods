import Three.BeneluxJointSum
import Three.BeneluxTightSharp
import Three.BeneluxTightFourth

/-!
# Common reverse powers and equality in the gap bound

If the three gcds have product at least y, their product is exactly
twice the gap. In every other case the right hand side of the sum
bound drops to 1, strengthening the obstruction to small reverse powers.
-/

set_option autoImplicit false
set_option exponentiation.threshold 500
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Tight

theorem exact_gap {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (force : ¬ (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < y) :
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x) := by
  rw [reorder hi hj hk ij jk ik] at force
  have d := triple_product_dvd x y
  have even : 2 ∣ y := by
    by_contra odd
    have h := triple_product hx lt
    simp only [odd,↓reduceIte,one_mul] at h
    exact force h
  simp only [even,↓reduceIte] at d
  exact ⟨even,(Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)).symm⟩

theorem reverse_28 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ¬ (x+i ∣ (y+i)^28 ∧ x+j ∣ (y+j)^28 ∧ x+k ∣ (y+k)^28) := by
  rintro ⟨r,s,t⟩
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := square_cube_sharp hx lt high hi hj ij sq cube
  have low : y^341 ≤ x^435 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven r s t (by decide) limit
  revert out
  decide +kernel

theorem gap_41 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x) := by
  obtain ⟨r,s,t⟩ := back
  apply exact_gap hx lt hi hj hk ij jk ik
  intro small
  have limit := show ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^1 < y^1 by
    simpa only [pow_one] using small
  have upper := square_cube_sharp hx lt high hi hj ij sq cube
  have low : y^341 ≤ x^435 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven r s t (by decide) limit
  revert out
  decide +kernel

theorem reverse_9 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^42 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5) :
    ¬ (x+i ∣ (y+i)^9 ∧ x+j ∣ (y+j)^9 ∧ x+k ∣ (y+k)^9) := by
  rintro ⟨r,s,t⟩
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := square_fourth hx lt (by omega) hi hj ij sq quart
  have low : y^77 ≤ x^126 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq quart fifth r s t (by decide) limit
  revert out
  decide +kernel

theorem reverse_10 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^52 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5) :
    ¬ (x+i ∣ (y+i)^10 ∧ x+j ∣ (y+j)^10 ∧ x+k ∣ (y+k)^10) := by
  rintro ⟨r,s,t⟩
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := square_fourth hx lt (by omega) hi hj ij sq quart
  have low : y^97 ≤ x^156 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq quart fifth r s t (by decide) limit
  revert out
  decide +kernel

theorem gap_13 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^42 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5)
    (back : x+i ∣ (y+i)^13 ∧ x+j ∣ (y+j)^13 ∧ x+k ∣ (y+k)^13) :
    2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x) := by
  obtain ⟨r,s,t⟩ := back
  apply exact_gap hx lt hi hj hk ij jk ik
  intro small
  have limit := show ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^1 < y^1 by
    simpa only [pow_one] using small
  have upper := square_fourth hx lt (by omega) hi hj ij sq quart
  have low : y^77 ≤ x^126 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq quart fifth r s t (by decide) limit
  revert out
  decide +kernel

#print axioms reverse_28
#print axioms gap_41
#print axioms reverse_10
#print axioms gap_13
end ErdosWoods.Three.Benelux.Tight
