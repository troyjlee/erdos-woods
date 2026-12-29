import Three.BeneluxReverseCentral
import Three.BeneluxReverseEndpoint

/-!
# Three reverse squares force a valuation gain beyond three everywhere

At any positive start, if the small entries divide the squares of their
partners then none of the large entries divides the corresponding cube.
The primes witnessing this conclusion are pairwise distinct.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem no_cubes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    (¬ y ∣ x^3) ∧ (¬ y+1 ∣ (x+1)^3) ∧ (¬ y+2 ∣ (x+2)^3) := by
  have high := beyond_initial hx lt s₀ s₁ s₂
  have large {a b : ℕ} (ha : 0 < a) (h : y ≤ b) (cap : b ∣ a^3) : 999 ≤ a := by
    by_contra! low
    have le := (Nat.le_of_dvd (Nat.pow_pos ha) cap).trans (Nat.pow_le_pow_left low.le 3)
    omega
  exact ⟨fun c => Edge.left (large hx le_rfl c) lt s₁ s₂ r₀ r₁ r₂ c,
    central hx lt s₀ s₁ s₂ r₀ r₂,
    fun c => Edge.right (large (by omega) (by omega) c) lt s₀ s₁ r₀ r₁ r₂ c⟩

private theorem valuation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cap : ¬ b ∣ a^3) :
    ∃ p ∈ b.primeFactors, 3*a.factorization p < b.factorization p := by
  by_contra! all
  apply cap
  rw [← Nat.factorization_le_iff_dvd hb.ne' (Nat.pow_pos ha).ne', Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases mem : p ∈ b.primeFactors
  · exact all p mem
  · rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at mem
    rw [mem]
    exact Nat.zero_le _

theorem three_gains {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    ∃ p ∈ y.primeFactors, ∃ q ∈ (y+1).primeFactors, ∃ r ∈ (y+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      3*x.factorization p < y.factorization p ∧
      3*(x+1).factorization q < (y+1).factorization q ∧
      3*(x+2).factorization r < (y+2).factorization r := by
  obtain ⟨a,b,c⟩ := no_cubes hx lt s₀ s₁ s₂ r₀ r₁ r₂
  obtain ⟨p,hp,P⟩ := valuation hx (by omega) a
  obtain ⟨q,hq,Q⟩ := valuation (by omega) (by omega) b
  obtain ⟨r,hr,R⟩ := valuation (by omega) (by omega) c
  refine ⟨p,hp,q,hq,r,hr,?_,?_,?_,P,Q,R⟩
  · rintro rfl
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      ((Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hp)).mpr (Nat.dvd_of_mem_primeFactors hq))
  · rintro rfl
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one
      ((Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hq)).mpr (Nat.dvd_of_mem_primeFactors hr))
  · rintro rfl
    have prime := Nat.prime_of_mem_primeFactors hp
    have u := s₀.symm.subset hp
    have v := s₂.symm.subset hr
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at u v
    have left : p^2 ∣ y := (prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have right : p^2 ∣ y+2 := (prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have le := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right left).mpr right)
    have lo := Nat.pow_le_pow_left prime.two_le 2
    omega

#print axioms no_cubes
#print axioms three_gains
end ErdosWoods.Three.Benelux.Reverse
