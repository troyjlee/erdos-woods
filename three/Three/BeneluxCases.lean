import Three.BeneluxInitial
import Three.BeneluxMixed
import Three.BeneluxFourth
import Three.BeneluxSquareCube
import Three.BeneluxCubicHeight
import Three.BeneluxSquareStep
import Three.BeneluxMixedInterval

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
    (((a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) →
      a^3 < b^2 ∧ b+1 < (a+1)^3) ∧
    (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) ∧
    (b ∣ a^3 → b+1 ∣ (a+1)^3 →
      346572 < a ∧ 5*b^3 < a^5 ∧
      (b^2 < 89*a^3 ∨ b^7 < 13*a^11) ∧
      (b^2 < 12900*a^3 ∨ b^11 < 100*a^17) ∧
      (b ∣ a^2 → b^4 < 76*a^5) ∧ (b+1 ∣ (a+1)^2 → (b+1)^4 < 76*(a+1)^5) ∧
      (b ∣ a^2 → b^3 < 9*a^4) ∧
      (b+1 ∣ (a+1)^2 → (b+1)^3 < 9*(a+1)^4)) := by
  have high : 1000000000 < b :=
    lt_of_not_ge fun lo => bad.not_ge (initial_bound ha lt left right lo)
  have exclude (eq : b+1 = (a+1)^2) : False :=
    bad.not_ge (dependent_bound ha lt left right (i:=1) (m:=2) (n:=1)
      (by decide) (by decide) (by rw [pow_one, eq]))
  have mixed := Mixed.classification ha lt left right
  refine ⟨high, ?_, ?_, ?_, Divisible.crossed_fourth_interval ha lt left right, ?_, ?_⟩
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
    have sharp := CubicCaps.sharp big.le lt left right
      (fun d => exclude (mixed (.inr ⟨d,r⟩)).1)
      (fun d => exclude (mixed (.inl ⟨d,l⟩)).1) l r
    have lo : 346572 < a := by
      by_contra! low
      have up := Nat.pow_le_pow_left low 5
      exact (by decide : ¬5*1000000000^3 < (346572:ℕ)^5)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high.le 3)).trans_lt (sharp.trans_le up))
    have heights := CubicCaps.height (by omega : 300000 ≤ a) lt left right
      (fun d => exclude (mixed (.inr ⟨d,r⟩)).1)
      (fun d => exclude (mixed (.inl ⟨d,l⟩)).1) l r
    exact ⟨lo, sharp, heights.1, heights.2,
      fun s => SquareStep.first ha lt high.le s r,
      fun s => SquareStep.second lt (by omega) l s,
      fun s => (SquareCube.first ha lt (by omega) s r).2,
      fun s => (SquareCube.second lt (by omega) l s).2⟩

#print axioms restrictions
end ErdosWoods.Three.Benelux
