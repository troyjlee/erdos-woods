import Three.BeneluxTightComparison

/-!
# Height bounds for the remaining small reverse exponents

At each threshold H the square and cube estimate gives
y^(9H-10) ≤ x^(11H). The joint gcd sum for the proposed reverse
exponents exceeds (H+1)/H, even allowing the full endpoint overlap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 30000
namespace ErdosWoods.Three.Benelux.Next
open Tight

theorem ceiling_42 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) :
    y < 2^649 := by
  by_contra! high
  obtain ⟨a,b,c⟩ := back
  have upper := (uniform_height hx lt hi hj ij sq cube).resolve_left (by omega)
  have low : y^5831 ≤ x^7139 := Joint.slope high upper (by decide)
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven a b c (by decide) limit
  revert out
  decide +kernel

theorem ceiling_43 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) :
    y < 2^1027 := by
  by_contra! high
  obtain ⟨a,b,c⟩ := back
  have upper := (uniform_height hx lt hi hj ij sq cube).resolve_left (by omega)
  have low : y^9233 ≤ x^11297 := Joint.slope high upper (by decide)
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven a b c (by decide) limit
  revert out
  decide +kernel

theorem ceiling_44 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    y < 2^2324 := by
  by_contra! high
  obtain ⟨a,b,c⟩ := back
  have upper := (uniform_height hx lt hi hj ij sq cube).resolve_left (by omega)
  have low : y^20906 ≤ x^25564 := Joint.slope high upper (by decide)
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven a b c (by decide) limit
  revert out
  decide +kernel

#print axioms ceiling_42
#print axioms ceiling_43
#print axioms ceiling_44
end ErdosWoods.Three.Benelux.Next
