import SpectralReverseMatrix
import SpectralPivotHeight

/-!
# Uniform entry bounds for reverse rows times any fixed integral matrix
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

namespace Fitted
variable {M S} (F : Fitted M S) (Q : R → ℕ)

variable (B : Matrix R R (𝓞 E))

theorem entry_bound (i j : R) {L : ℝ} (hl : 1 ≤ L) (hq : (Q i:ℝ) ≤ L) :
    ‖σ (F.reverseMatrix Q i j:E)‖ ≤ L * (radius σ + ‖F.c σ i j‖) := by
  have h := (norm_sub_norm_le _ _).trans (F.near σ Q i j)
  rw [norm_mul,Complex.norm_natCast] at h
  have hn : 0 ≤ radius σ := by unfold radius; positivity
  linarith only [h,mul_le_mul_of_nonneg_right hq (norm_nonneg (F.c σ i j)),
    mul_le_mul_of_nonneg_right hl hn]

def factor (i k : R) :=
  ∑ j, (radius σ + ‖F.c σ i j‖) * ‖σ (B j k:E)‖

theorem product_bound (i k : R) {L : ℝ} (hl : 1 ≤ L) (hq : (Q i:ℝ) ≤ L) :
    ‖σ ((F.reverseMatrix Q * B) i k:E)‖ ≤ L * F.factor σ B i k := by
  rw [factor,Finset.mul_sum,Matrix.mul_apply]
  simp only [map_sum,map_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.entry_bound σ Q i j hl hq) (norm_nonneg _)

theorem growth :
    ∀ᶠ G : ℝ in atTop, ∀ Q : R → ℕ, (∀ i, (Q i:ℝ) ≤ exp (G^3)) →
      Short (F.reverseMatrix Q * B) (exp (G^4)) := by
  have h : ∀ᶠ G : ℝ in atTop, ∀ τ : E →+* ℂ, ∀ i k, F.factor τ B i k ≤ G :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with G hg hG
  intro Q hQ τ i k
  have h0 : 0 ≤ G := zero_le_one.trans hG
  refine (F.product_bound τ Q B i k (one_le_exp (by positivity)) (hQ i)).trans ?_
  have hh : G ≤ exp (G^4-G^3) := by
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hG (n:=3))
      (sub_nonneg.mpr hG)]
  exact (mul_le_mul_of_nonneg_left ((hg τ i k).trans hh) (exp_pos _).le).trans_eq
    (by rw [←exp_add];congr 1;ring)

#print axioms growth

end Fitted

end ErdosWoods.Comparison.Orders.Metric
