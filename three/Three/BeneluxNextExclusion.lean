import Three.BeneluxNextChecked
import Three.BeneluxNextSound
import Three.BeneluxTightExclusion

/-!
# Exclusion of the common reverse exponent 42

No placement of the forward square, cube and seventh power admits
a common reverse exponent of 42. A prime witnesses the failure at
one of the three positions, for every pair of positive starts.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Next

theorem reverse_42 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ¬ (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) :=
  exhaust hx lt same hi hj hk ij jk ik sq cube seven Traversal.checked

theorem large_drop {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 42*(y+s).factorization p < (x+s).factorization p ∧
      p^43 ∣ x+s := by
  apply Tight.loss (m:=42) hx lt same
  intro cap
  exact reverse_42 hx lt same hi hj hk ij jk ik sq cube seven ⟨cap i hi,cap j hj,cap k hk⟩

#print axioms reverse_42
#print axioms large_drop
end ErdosWoods.Three.Benelux.Next
