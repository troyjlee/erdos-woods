import Three.BeneluxScanChecked
import Three.BeneluxScanSound
import Three.BeneluxTightExclusion

/-! # No common reverse power 43 with forward powers 2, 3 and 7 -/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Search43

theorem reverse_43 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ¬ (x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) :=
  Scan.exhaust hx lt same hi hj hk ij jk ik sq cube seven Scan.checked

theorem large_drop {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 43*(y+s).factorization p < (x+s).factorization p ∧
      p^44 ∣ x+s := by
  apply Tight.loss (m:=43) hx lt same
  intro cap
  exact reverse_43 hx lt same hi hj hk ij jk ik sq cube seven ⟨cap i hi,cap j hj,cap k hk⟩

#print axioms reverse_43
#print axioms large_drop
end ErdosWoods.Three.Benelux.Search43
