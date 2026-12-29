import Three.BeneluxReverse
import Three.BeneluxReverseQuartic

/-!
# Mixed cube and fourth-power exclusions for all reverse-square matches

If all three smaller entries divide the squares of their partners, a
forward cube in one column forces a gain strictly beyond the fourth
power in each of the other two columns.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem fourth {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2)
    {i j : ℕ} (hi : i < 3) (hj : j < 3) (ij : i ≠ j)
    (f : y+i ∣ (x+i)^3) : ¬ y+j ∣ (x+j)^4 := by
  have support (k : ℕ) (hk : k < 3) : (x+k).primeFactors = (y+k).primeFactors := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact s₀
    · exact s₁
    · exact s₂
  have back (k : ℕ) (hk : k < 3) : x+k ∣ (y+k)^2 := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact r₀
    · exact r₁
    · exact r₂
  let k := 3-(i+j)
  have hk : k < 3 := by unfold k; omega
  have high := beyond_initial hx lt s₀ s₁ s₂
  have cost := reverse_square (by omega) (by omega) (support k hk) (back k hk)
  intro g
  have bad := fourth_gcd hx lt high (i:=i) (j:=j) (k:=k)
    (by omega) (by omega) (by omega) ij (by unfold k; omega) (by unfold k; omega)
    (back i hi) (back j hj) f g
  omega

/-- Prime valuation form of the fourth-power obstruction. -/
theorem witness {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2)
    {i j : ℕ} (hi : i < 3) (hj : j < 3) (ij : i ≠ j)
    (f : y+i ∣ (x+i)^3) :
    ∃ p ∈ (y+j).primeFactors, 4*(x+j).factorization p < (y+j).factorization p := by
  by_contra! all
  apply fourth hx lt s₀ s₁ s₂ r₀ r₁ r₂ hi hj ij f
  rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.pow_pos (by omega : 0 < x+j)).ne',
    Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases mem : p ∈ (y+j).primeFactors
  · exact all p mem
  · rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at mem
    rw [mem]
    exact Nat.zero_le _

#print axioms fourth
#print axioms witness
end ErdosWoods.Three.Benelux.Reverse
