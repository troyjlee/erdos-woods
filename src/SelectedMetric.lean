import SelectedPivotLog
import SelectedScale
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The metric on the two generating forms

At an infinite place, multiply on the right by the image of the inverse
column matrix. This gives the exact coordinates defining the selected
height. The basis change has determinant of absolute value one.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical


namespace Selected
variable {E : Type*} [Field E]

theorem coordinates_mul (z : E) (hz : z⁻¹-z ≠ 0) (x : Fin 2 → E) :
    x ᵥ* (Q z)⁻¹ = coordinates z x := by
  have h : coordinates z x ᵥ* Q z = x := by
    have he : coordinates z x = ![coordinates z x 0, coordinates z x 1] := by
      funext i
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl
    rw [he,vecMul_Q,row_coordinates hz]
  have hu : IsUnit (Q z).det := by rw [det_Q];exact isUnit_iff_ne_zero.mpr hz
  calc
    _ = (coordinates z x ᵥ* Q z) ᵥ* (Q z)⁻¹ := congrArg (· ᵥ* (Q z)⁻¹) h.symm
    _ = _ := by rw [vecMul_vecMul,mul_nonsing_inv _ hu,vecMul_one]

def metric (z : E) (σ : E →+* ℂ) : Pairing ℂ := (Q z)⁻¹.map σ

def chart (z : E) (σ : E →+* ℂ) (M : Pairing E) : Pairing ℂ :=
  M.map σ * metric z σ

theorem chart_coord (z : E) (hz : z⁻¹-z ≠ 0) (σ : E →+* ℂ) (M : Pairing E)
    (i j : Fin 2) : chart z σ M i j = σ (coordinates z (M i) j) := by
  rw [chart,metric,← Matrix.map_mul,Matrix.map_apply,← coordinates_mul z hz]
  rfl


theorem chart_log (z : E) (hz : z⁻¹-z ≠ 0) (σ : E →+* ℂ) (M : Pairing E) :
    log (firstSq (chart z σ M)) / 2 = archLog z (InfinitePlace.mk σ) (M 0) := by
  simp only [firstSq,chart_coord z hz,archLog,InfinitePlace.apply]

end Selected

namespace Radicals
open Selected
variable {E : Type*} [Field E] [NumberField E] {t : ℚ} (r : Radicals t E)

theorem metric_det (σ : E →+* ℂ) : ‖(metric r.z σ).det‖ = 1 := by
  have hd : ‖σ (Q r.z).det‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    rw [← norm_pow,← map_pow,det_Q,r.determinant_unit,map_neg,map_one,norm_neg,norm_one,one_pow]
  have hu : IsUnit (Q r.z).det := by rw [det_Q]; exact isUnit_iff_ne_zero.mpr r.signed_det
  have he := congrArg (fun A : Pairing E => ‖σ A.det‖) (mul_nonsing_inv _ hu)
  rw [det_mul,map_mul,norm_mul,hd,one_mul,det_one,map_one,norm_one] at he
  change ‖(σ.mapMatrix (Q r.z)⁻¹).det‖ = 1
  rw [← RingHom.map_det]
  exact he

theorem chart_det (σ : E →+* ℂ) (M : Pairing E) :
    ‖(chart r.z σ M).det‖ = ‖σ M.det‖ := by
  rw [chart,det_mul,norm_mul,r.metric_det,mul_one]
  exact congrArg norm (σ.map_det M).symm

theorem chart_log_pivot (σ : E →+* ℂ) {M : Pairing E} (h : M.det ≠ 0)
    (n : ℕ) (i : Rows n) :
    log (√(pivotSq n (chart r.z σ M) i)) =
      (2 * (i.val:ℝ) - n) * archLog r.z (InfinitePlace.mk σ) (M 0) +
      (n - (i.val:ℝ)) * log ‖σ M.det‖ - log (n.choose i.val)/2 := by
  have hn : (chart r.z σ M).det ≠ 0 := by
    rw [← norm_ne_zero_iff,r.chart_det]
    exact norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr h)
  rw [log_pivot n _ hn,chart_log _ r.signed_det,r.chart_det]

end Radicals
end ErdosWoods.Comparison.Orders
