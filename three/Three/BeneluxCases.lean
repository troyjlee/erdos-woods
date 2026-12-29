import Three.BeneluxInitial
import Three.BeneluxMixed
import Three.BeneluxFourth
import Three.BeneluxSquareCube
import Three.BeneluxCubicCaps

/-!
# Cases left by the divisibility tests

This file assembles restrictions on a possible violation of the
odd-radical inequality. It uses the kernel-checked initial interval
and the elementary arguments, independently of the abc theorem.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

theorem restrictions {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) < fresh a b) :
    1000000000 < b ∧
    (∀ h : ℕ, 0 < h → b ∣ h*a^2 → b+1 ∣ h*(a+1)^2 → (fresh a b)^2 < h) ∧
    (a ∣ b → ¬ b+1 ∣ (a+1)^3) ∧
    (a+1 ∣ b+1 → ¬ b ∣ a^3) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) ∧
    (b ∣ a^3 → b+1 ∣ (a+1)^3 →
      1000 < a ∧ b^3 < 4*a^5 ∧
      (b ∣ a^2 → b^3 < 9*a^4) ∧
      (b+1 ∣ (a+1)^2 → (b+1)^3 < 9*(a+1)^4)) := by
  have high : 1000000000 < b :=
    lt_of_not_ge fun lo => bad.not_ge (initial_bound ha lt left right lo)
  have exclude (eq : b+1 = (a+1)^2) : False :=
    bad.not_ge (dependent_bound ha lt left right (i:=1) (m:=2) (n:=1)
      (by decide) (by decide) (by rw [pow_one, eq]))
  refine ⟨high, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh l r
    exact (Nat.pow_le_pow_left (fresh_le_gap lt) 2).trans_lt
      (multiplier_gap lt hh l r).2
  · intro d cap
    exact exclude (Mixed.classification ha lt left right (.inr ⟨d,cap⟩)).1
  · intro d cap
    exact exclude (Mixed.classification ha lt left right (.inl ⟨d,cap⟩)).1
  · intro d e
    exact not_or.mp fun cap => exclude (Divisible.fourth_cap ha lt left right d e cap).1
  · intro l r
    have big : 1000 < a := by
      by_contra! low
      exact high.not_ge ((Nat.le_of_dvd (Nat.pow_pos ha) l).trans (Nat.pow_le_pow_left low 3))
    exact ⟨big, CubicCaps.size big.le lt l r,
      fun s => (SquareCube.first ha lt (by omega) s r).2,
      fun s => (SquareCube.second lt (by omega) l s).2⟩

#print axioms restrictions
end ErdosWoods.Three.Benelux
