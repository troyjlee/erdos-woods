import FourBound

/-!
# Equivalent formulations and the two possible minimum lengths
-/

set_option autoImplicit false
namespace ErdosWoods
open Comparison

/-- At zero, offset one compares 1 with a number at least 2. -/
theorem prime_witness {x y : ℕ} (h : x < y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∣ y + i ∧ ¬ p ∣ x + i := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : y + 1 ≠ 1)
    exact ⟨1, by decide, p, hp, hd, hp.not_dvd_one⟩
  exact four_one_sided hx h

/-- Divisibility is literal, so every prime divides zero. -/
theorem four_by_divisibility {x y : ℕ}
    (h : ∀ i < 4, ∀ p : ℕ, p.Prime → (p ∣ x+i ↔ p ∣ y+i)) : x = y := by
  rcases lt_trichotomy x y with hlt | he | hgt
  · obtain ⟨i, hi, p, hp, hd, hn⟩ := prime_witness hlt
    exact (hn ((h i hi p hp).mpr hd)).elim
  · exact he
  · obtain ⟨i, hi, p, hp, hd, hn⟩ := prime_witness hgt
    exact (hn ((h i hi p hp).mp hd)).elim

theorem four_from_one {x y : ℕ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ p : ℕ, p.Prime → (p ∣ x+i ↔ p ∣ y+i)) : x = y := by
  suffices x + 1 = y + 1 by omega
  apply four_by_divisibility
  intro i hi p hp
  simpa only [Nat.add_assoc] using h (1+i) (by omega) (by omega) p hp

theorem all_longer {k : ℕ} (hk : 4 ≤ k) (x y : ℕ)
    (h : ∀ i < k, (x+i).primeFactors = (y+i).primeFactors) : x = y :=
  four_explicit x y fun i hi => h i (hi.trans_le hk)

/-- The two windows (2,3) and (8,9) rule out length two. -/
theorem two_ambiguous : ¬ Separates 2 := by
  intro h
  have bad : 2 = (8:ℕ) := h 2 8 (by decide) (by decide) (by
    intro i hi
    interval_cases i
    · exact (Nat.primeFactors_pow 2 (by decide : 3 ≠ 0)).symm
    · exact (Nat.primeFactors_pow 3 (by decide : 2 ≠ 0)).symm)
  omega

theorem minimum_length :
    ∃ k : ℕ, (k = 3 ∨ k = 4) ∧ ∀ l : ℕ, Separates l ↔ k ≤ l := by
  classical
  have h : ∃ k : ℕ, Separates k := ⟨4, separates_four⟩
  have hmin := Nat.find_spec h
  have hu := Nat.find_min' h separates_four
  have hl : ¬ Nat.find h ≤ 2 := fun hle => two_ambiguous (separates_of_le hmin hle)
  exact ⟨Nat.find h, by omega, fun _ => ⟨Nat.find_min' h, separates_of_le hmin⟩⟩

#print axioms four_by_divisibility
#print axioms four_from_one
#print axioms all_longer
#print axioms minimum_length
end ErdosWoods
