import P.M97899

/-!
# Shorter extension grids

Adapted from Project 11, P.M54950, P.M27142 and P.M97899, under the Apache License 2.0.
-/

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open w439130.E.w999802 (w875686)

/-- The fourth-order accuracy uses only t⁵ auxiliary slots.
The quadratic loss scales as t⁵(t⁻⁴)². -/
def shortCount (t : ℝ) : ℕ := ⌈t ^ 5 / 256⌉₊

def shortSum (t : ℝ) : ℝ≥0 := 2 + shortCount t / 2

def shortLoss (t η l ν e r : ℝ) : ℝ := w469999 η l / (ν - 1) + 4 * e + shortCount t * e ^ 2 / ν + r * (shortCount t + 2)
def shortTolerance (t : ℝ) : ℝ := 16 * (t⁻¹ ^ 4 / √t) + 255 * t⁻¹ ^ 6

def ShortDual : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  w111917 p n t η l → 2 ≤ ν → w593731 V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, w225675 (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (shortCount t + 2) → V.M.F, (∀ v, (a v).v463997 = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (v272779 _ v))) - w469999 η l / (ν - 1)) ≤ w530770 (w512847 p (v272779 _) a σ) (γ σ)

def ShortEstimate : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (shortCount t + 2) → V.M.F) (σ : ℤ), w111917 p n t η l → 10 ≤ ν → w593731 V t η l ν q → e ≤ ν / 5 →
  (∀ v, w225675 (y v) = r ∧ dist (y v) (q (v272779 _ v)) ≤ e - 1 ∧ (a v).v463997 = 0 ∧ dist (a v) (v467792 v • y v) ≤ r₀) →
  ∑ v, w225675 (a v) - w225675 (w512847 p (v272779 _) a σ) ≤ shortLoss t η l ν e (2 * r₀)

def ShortTransport : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j : ℕ} {t η l : ℝ} (S : w379801 w103826 n l η)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (σ : ℤ), w111917 p n t η l → w875686 S → j < n → w369767 (v908891 E₁ E₂) →
  dist ((shortSum t)⁻¹ • w512847 p (v272779 (shortCount t + 2)) (fun v => v467792 v • v532100 S.T j E₁ E₂ (v272779 _ v)) σ)
    (v532100 S.T j E₁ E₂ σ) ≤ 3 * lo η l * (shortTolerance t + t⁻¹ ^ 6)

theorem shortSum_coe (t : ℝ) : (shortSum t : ℝ) = 2 + (shortCount t : ℝ) / 2 := by
  simp [shortSum]

theorem shortCount_le {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((shortCount t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (shortCount t : ℝ) < t ^ 5 / 256 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 15 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 5 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 5 * t ^ 15 := by ring
  push_cast
  nlinarith

theorem shortTolerance_cap {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 6 ≤ shortTolerance t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (w503505.w011046 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 5 ≤ shortTolerance t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    have h : t⁻¹ ^ 5 ≤ t⁻¹ ^ 4 / √t := by
      rw [pow_succ, div_eq_mul_inv]
      gcongr
    unfold shortTolerance
    linarith only [h, pow_pos x0 5, pow_pos x0 6]
  have w694113 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 6 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have w033666 : 62 * t⁻¹ ^ 1 ≤ 1 := by
    have : t⁻¹ ^ 1 ≤ (10⁻¹ ^ 6) ^ 1 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 1 ≤ 1 by norm_num]
  have w574061 : 31 * t⁻¹ ^ 6 ≤ t⁻¹ ^ 5 / 2 := by
    have : t⁻¹ ^ 6 = t⁻¹ ^ 5 * t⁻¹ ^ 1 := by ring
    rw [this]
    nlinarith [pow_pos x0 5]
  linarith


end w439130.E.w969710
