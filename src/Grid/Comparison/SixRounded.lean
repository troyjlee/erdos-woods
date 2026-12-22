module

public import Grid.Comparison.SixSmallChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the local estimates

The cap for an unmeasured marked numerator or denominator depends on
the prime and, at 2, on whether the denominator is an exact square.
All possible charges are bounded by the same integer table used in
the finite optimization.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

def cap (j : Row) (p : ℕ) : ℕ :=
  if 5 ≤ p then 12 else if p = 3 then 18 else if j.square then 12 else 24

noncomputable def unmeasuredFloor (j : Row) (p f : ℕ) : ℝ :=
  if f = 0 then (if 5 ≤ p then 0 else -(1/2))
  else ((f:ℝ) - cap j p)/12

noncomputable def localLoss (s : Size) (j : Row) (p : ℕ) (v : Site) : ℝ :=
  if v.1 = 0 then (mass2 s:ℝ) * max 0 (-unmeasuredFloor j p v.2)
  else if 5 ≤ p then measuredCost s v.1 else smallCost s p v.1

theorem small_or_large {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h := hp.two_le
  have ne : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  omega

theorem cap_scale (s : Size) (n f : ℕ) :
    (factor:ℝ) * ((mass2 s:ℝ) * max 0 (-(((f:ℝ)-n)/12))) ≤
      (((Thousand.catalog s).twelfth * (n-f) : ℕ):ℝ) := by
  have b := (Thousand.loss_checks s).mass
  rw [← mul_assoc,Nat.cast_mul]
  rcases le_total f n with h|h
  · have l : (f:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_right (by linarith : 0 ≤ -(((f:ℝ)-n)/12))]
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr l)]
  have l : (n:ℝ) ≤ f := by exact_mod_cast h
  rw [max_eq_left (by linarith : -(((f:ℝ)-n)/12) ≤ 0),mul_zero]
  positivity

theorem scale_local (s : Size) (j : Row) {p : ℕ} (hp : p.Prime) (v : Site) :
    (factor:ℝ) * localLoss s j p v ≤ (Thousand.catalog s).loss p j v := by
  unfold localLoss Calibration.loss
  by_cases he : v.1 = 0
  · rw [ite_eq_left he]
    by_cases hf : v.2 = 0
    · by_cases hl : 5 ≤ p
      · simp [unmeasuredFloor,hf,hl]
        positivity
      simp only [unmeasuredFloor,hf,hl,Calibration.special,he,↓reduceIte,
        neg_neg,max_eq_right (by norm_num : (0:ℝ) ≤ 1/2),Nat.cast_mul,Nat.cast_ofNat]
      linarith only [(Thousand.loss_checks s).mass]
    have h := cap_scale s (cap j p) v.2
    rw [unmeasuredFloor,ite_eq_right hf]
    split
    · rename_i hl
      rw [Nat.cast_add]
      apply le_add_of_nonneg_of_le (by positivity)
      simpa only [Calibration.V,cap,hf,hl,↓reduceIte] using h
    rename_i hl
    simpa only [Calibration.special,cap,he,hf,hl,↓reduceIte] using h
  rw [ite_eq_right he]
  split
  · rw [Nat.cast_add]
    exact le_add_of_le_of_nonneg (ordinary_measured s (Nat.pos_of_ne_zero he)) (by positivity)
  rename_i hl
  have small : p = 2 ∨ p = 3 := by have := small_or_large hp; omega
  rw [Calibration.special,ite_eq_right he]
  exact exceptional_measured s small (Nat.pos_of_ne_zero he)

#print axioms scale_local
end ErdosWoods.Comparison.Four.Spectral
