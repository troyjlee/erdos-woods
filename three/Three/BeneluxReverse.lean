import Three.BeneluxInitial
import Three.BeneluxReverseCube
import Three.BeneluxReverseSquare

/-!
# Reverse divisibility in three-term support matches

Only the removal of small x in the two-cube argument requires the
finite Benelux bound. The large-x proof and the complete square argument
are separate, in BeneluxReverseCube and BeneluxReverseSquare.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem beyond_initial {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    1000000000 ≤ y := by
  by_contra! low
  have high := start hx lt s₀ s₂
  rcases obstruction lt (high.trans lt) s₀.symm.subset s₂.symm.subset with h|h
  · exact h.not_ge ((initial_bound hx lt s₀ s₁ low.le).trans (min_le_left _ _))
  · exact h.not_ge ((initial_bound (Nat.succ_pos x) (Nat.succ_lt_succ lt) s₁ s₂ low).trans
      (min_le_right _ _))

/-- Two forward cubic divisibilities force the square of the remaining
gcd below twice the smaller start. -/
theorem cube_gcd {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (y+1 ∣ (x+1)^3 → y+2 ∣ (x+2)^3 → (x.gcd y)^2 < 2*x) ∧
    (y ∣ x^3 → y+2 ∣ (x+2)^3 → ((x+1).gcd (y+1))^2 < 2*x) ∧
    (y ∣ x^3 → y+1 ∣ (x+1)^3 → ((x+2).gcd (y+2))^2 < 2*x) := by
  by_cases large : 512 ≤ x
  · exact third_gcd large lt s₀ s₁ s₂
  have hi := beyond_initial hx lt s₀ s₁ s₂
  have no (i : ℕ) (h : i ≤ 2) (cap : y+i ∣ (x+i)^3) : False := by
    have bound := (Nat.le_of_dvd (Nat.pow_pos (show 0 < x+i by omega)) cap).trans
      (Nat.pow_le_pow_left (show x+i ≤ 513 by omega) 3)
    omega
  exact ⟨fun a _ => (no 1 (by decide) a).elim,
    fun a _ => (no 0 (by decide) a).elim, fun a _ => (no 0 (by decide) a).elim⟩

/-- In any order, two forward cubes and a reverse square are impossible. -/
theorem cubes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (y+1 ∣ (x+1)^3 → y+2 ∣ (x+2)^3 → ¬ x ∣ y^2) ∧
    (y ∣ x^3 → y+2 ∣ (x+2)^3 → ¬ x+1 ∣ (y+1)^2) ∧
    (y ∣ x^3 → y+1 ∣ (x+1)^3 → ¬ x+2 ∣ (y+2)^2) := by
  obtain ⟨l,m,r⟩ := cube_gcd hx lt s₀ s₁ s₂
  exact ⟨fun a b c => (l a b).not_ge (reverse_square hx lt s₀ c),
    fun a b c => (m a b).not_ge (le_trans (by omega) (reverse_square (by omega) (by omega) s₁ c)),
    fun a b c => (r a b).not_ge (le_trans (by omega) (reverse_square (by omega) (by omega) s₂ c))⟩

#print axioms cubes
end ErdosWoods.Three.Benelux.Reverse
