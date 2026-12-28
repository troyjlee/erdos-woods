import Three.Simplex.Compare
import Three.Simplex.Strip
import Three.Simplex.Cover

/-! # Upper and lower density on a simplex -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 w733344 v080436 w340883)

variable {B : Type} [Fintype B] [DecidableEq B] {D : Finset B} {P : w478944} {h : B → ℝ} {v : ℝ≥0}

def rate (P : w478944) (v : ℝ≥0) : ℝ :=
  (2 * Real.pi * (v:ℝ))⁻¹ * Real.exp (-((P.A+P.Δ)^2+(32*P.Δ)^2)/(2*v))

theorem rate_nonneg (P : w478944) (v : ℝ≥0) : 0 ≤ rate P v := by
  unfold rate
  positivity

theorem density_eq (v : ℝ≥0) (x y : ℝ) : density v (x,y) =
    (2 * Real.pi * (v:ℝ))⁻¹ * Real.exp (-(x^2 + y^2)/(2*v)) := by
  simp only [density, gaussianPDFReal,sub_zero]
  rw [mul_mul_mul_comm,← mul_inv,Real.mul_self_sqrt (by positivity),← Real.exp_add]
  congr 2
  ring

theorem falls {z : ℝ × ℝ} (hx : |z.1| ≤ P.A+P.Δ) (hy : |z.2| ≤ 32*P.Δ) :
    rate P v ≤ density v z := by
  obtain ⟨x,y⟩ := z
  rw [density_eq,rate]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ax := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ay := pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp only [sq_abs] at ax ay
  linarith only [ax,ay]

theorem rises {z : ℝ × ℝ} {u k w : ℝ} (hv : v ≠ 0) (hA : 0 ≤ P.A+P.Δ) (hx : P.A+P.Δ - u ≤ z.1)
    (hw : 0 ≤ w) (hx' : w ≤ P.A+P.Δ-z.1) (hy : w ≤ z.2)
    (hc : 2*(P.A+P.Δ)*u+(32*P.Δ)^2-2*w^2 ≤ 2*(v:ℝ)*k) :
    density v z ≤ Real.exp k * rate P v := by
  obtain ⟨x,y⟩ := z
  rw [density_eq,rate,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have vp : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  rw [← sub_le_iff_le_add,←sub_div, div_le_iff₀ (by positivity)]
  linarith only [hc, pow_le_pow_left₀ hw hx' 2, pow_le_pow_left₀ hw hy 2,
    mul_le_mul_of_nonneg_left hx hA]

theorem inward (hB : Fintype.card B = 16) (hd : 6 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (ω : v080436 B) (hω : ω ∈ chamber P 6 0 D) (i : B) :
    |(ω i).1| ≤ P.A+P.Δ ∧ |(ω i).2| ≤ 32*P.Δ := by
  have h := local_bounds hω.2 (by linarith) (by norm_num) i
  have hz := (hω.1.1 i).2
  have hy := (hω.1.2 i).1
  simp only [hB,Nat.cast_ofNat,w478944.y,Pi.zero_apply,sub_zero,w340883] at h hz
  split_ifs at h <;> constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem outward (hB : Fintype.card B = 16) (hh : ∀ i ∈ D, h i = 0)
    (hd : 0 ≤ P.Δ) (ω : v080436 B) (hω : ω ∈ chamber P 0 h D) (i : B) :
    P.A + P.Δ - (32*P.Δ+96+h i) ≤ (ω i).1 ∧ h i ≤ P.A+P.Δ-(ω i).1 ∧ h i ≤ (ω i).2 := by
  have u := local_bounds hω.2 (by linarith) (by norm_num) i
  simp only [hB,Nat.cast_ofNat,w478944.y] at u
  refine ⟨by linarith only [u.2], ?_, ?_⟩
  · split_ifs at u <;> linarith only [u.1,hd]
  · by_cases hi : i ∈ D
    · rw [hh i hi]
      exact (hω.1.2 i).1
    · have hx := (hω.1.1 i).1
      simp only [hi,↓reduceIte,w340883] at hx u
      linarith only [hx,u.1]

end ErdosWoods.Three.Simplex
