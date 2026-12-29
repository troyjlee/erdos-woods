import Three.BeneluxTightPowers
import Three.BeneluxSquareEleven

/-!
# Adjacent square and cube positions

Use the 11/9 estimate when the square and cube are neighbours. In the
absence of the full endpoint overlap the decreasing primes give the
stronger lower bound 2^129, so this estimate always applies.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5300
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem adjacent {x y i j : ℕ} (hx : 0 < x) (high : 2^106 ≤ y)
    (hi : i < 3) (near : i+1=j ∨ j+1=i)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) : y^9 ≤ 2^10*x^11 := by
  have tall : 4*10^31 ≤ y+i := by omega
  have large : 100 ≤ x := by
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    by_contra! small
    have u := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 101) 2)
    omega
  have first : (y+i)^9 < 800*(x+i)^11 := by
    rcases near with rfl|rfl
    · rw [←add_assoc,←add_assoc] at cube
      exact SquareStep.first_eleven (by omega) tall sq cube
    · rw [←add_assoc,←add_assoc] at sq ⊢
      rw [←add_assoc] at tall
      exact SquareStep.second_eleven tall cube sq
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 50^11)
  calc
    _ ≤ 50^11*(800*(x+i)^11) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) _).trans first.le)
    _ = 800*(50*(x+i))^11 := by rw [mul_pow,mul_left_comm]
    _ ≤ 800*(51*x)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (800*51^11)*x^11 := by rw [mul_pow,mul_assoc]
    _ ≤ (50^11*2^10)*x^11 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := mul_assoc _ _ _

theorem adjacent_ceiling {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (near : i+1=j ∨ j+1=i)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    y < 2^468 := by
  by_contra! high
  obtain ⟨r,s,t⟩ := back
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := adjacent hx (by omega) hi near sq cube
  have low : y^4202 ≤ x^5148 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven r s t (by decide) limit
  revert out
  decide +kernel

/-- Outside the exact even gap, the full prime cost survives. -/
theorem no_overlap {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (ordinary : ¬ (2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x))) :
    2^129 < y ∧
    ¬ (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) ∧
    ((i+1=j ∨ j+1=i) → ¬ (x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44)) := by
  have small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < y := by
    by_contra bad
    exact ordinary (exact_gap hx lt hi hj hk ij jk ik bad)
  have limit : ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^1 < y^1 := by
    simpa only [pow_one] using small
  have floor := (cost_floor hx lt same hi hj hk ij jk ik sq cube seven).1
  have high : 2^129 < y := by
    apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) : 0 < y^41)).mp
    exact (floor.trans_lt (Nat.pow_lt_pow_left small (by decide))).trans_eq (pow_succ' y 41)
  refine ⟨high,?_,?_⟩
  · rintro ⟨r,s,t⟩
    have upper := square_cube_sharp hx lt (by omega) hi hj ij sq cube
    have low : y^509 ≤ x^645 := Joint.slope high.le upper (by decide)
    have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
      sq cube seven r s t (by decide) limit
    revert out
    decide +kernel
  · rintro near ⟨r,s,t⟩
    have upper := adjacent hx (by omega) hi near sq cube
    have low : y^1151 ≤ x^1419 := Joint.slope high.le upper (by decide)
    have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
      sq cube seven r s t (by decide) limit
    revert out
    decide +kernel

#print axioms no_overlap
#print axioms adjacent
#print axioms adjacent_ceiling
end ErdosWoods.Three.Benelux.Tight
