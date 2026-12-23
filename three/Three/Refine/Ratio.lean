import Three.Volume.Chosen

/-!
# Comparing one displaced Gaussian rectangle to the original rectangle

Keep the actual shift in the exponent and charge 1/100000 for
the change in interval length. This refines the PDF comparison
in Project 11, P.M38660.w447165.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Refine.Box
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open w357961.w560388.w846893 (v973332)
open Volume Volume.Two Ambient Threshold

theorem ratio {v : ℝ≥0} {A Δ k c : ℝ} (hv : 0 < (v:ℝ))
    (hΔ : 2400000 ≤ Δ)
    (shift : 2*A*(Δ+6+k)+(2*Δ)^2 ≤ 2*v*(c-1/100000)) :
    (Δ + 6) * gaussianPDFReal 0 v (A-Δ-6-k) * (Δ * gaussianPDFReal 0 v 0) ≤
      Real.exp c * ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ))) := by
  have d : 0 ≤ Δ := by linarith only [hΔ]
  have w911673 : 0 ≤ Δ - 6 := by linarith only [hΔ]
  have h₁ : Δ + 6 ≤ Real.exp (1/100000) * (Δ - 6) := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/100000)) w911673
    linarith only [he,hΔ]
  have h₂ : Real.exp (-(A-Δ-6-k)^2 / (2 * v)) ≤ Real.exp (c-1/100000) *
      (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))) := by
    rw [←Real.exp_add, ←Real.exp_add, Real.exp_le_exp, ←add_div]
    have h : 0 < 2 * (v:ℝ) := by positivity
    rw [← sub_le_iff_le_add, ←sub_div, div_le_iff₀ h]
    linarith only [shift,sq_nonneg (Δ+6+k)]
  have w354342 : Real.exp c = Real.exp (1/100000) * Real.exp (c-1/100000) := by
    rw [←Real.exp_add]; congr 1; ring
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have h0 : Real.exp (-(0 : ℝ) ^ 2 / (2 * v)) = 1 := by simp
  rw [hg, hg, hg, hg, h0, w354342]
  have hC : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
  calc (Δ + 6) * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(A-Δ-6-k) ^ 2 / (2 * v))) *
        (Δ * ((√(2 * Real.pi * v))⁻¹ * 1))
      = ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Δ + 6) * Real.exp (-(A-Δ-6-k) ^ 2 / (2 * v))) := by ring
    _ ≤ ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Real.exp (1/100000) * (Δ - 6)) * (Real.exp (c-1/100000) *
            (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le w911673)) (by positivity)
    _ = _ := by ring

end ErdosWoods.Three.Refine.Box
