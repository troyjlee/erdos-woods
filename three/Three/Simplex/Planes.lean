import Three.Simplex.Compare
import Three.Simplex.Strip
import Three.Simplex.Zone

/-! # Upper and lower density on a simplex -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 w733344 v080436 w340883)

variable {B : Type} [Fintype B] {P : w478944} {h : B → ℝ} {v : ℝ≥0}

def rate (P : w478944) (v : ℝ≥0) : ℝ :=
  (2 * Real.pi * (v:ℝ))⁻¹ * Real.exp (-(P.A^2+(17*P.Δ)^2)/(2*v))

theorem rate_nonneg (P : w478944) (v : ℝ≥0) : 0 ≤ rate P v := by
  unfold rate
  positivity

theorem density_eq (v : ℝ≥0) (x y : ℝ) : density v (x,y) =
    (2 * Real.pi * (v:ℝ))⁻¹ * Real.exp (-(x^2 + y^2)/(2*v)) := by
  simp only [density, gaussianPDFReal,sub_zero]
  rw [mul_mul_mul_comm,← mul_inv,Real.mul_self_sqrt (by positivity),← Real.exp_add]
  congr 2
  ring

theorem falls {z : ℝ × ℝ} (hx : |z.1| ≤ P.A) (hy : |z.2| ≤ 17*P.Δ) :
    rate P v ≤ density v z := by
  obtain ⟨x,y⟩ := z
  rw [density_eq,rate]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ax := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ay := pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp only [sq_abs] at ax ay
  linarith only [ax,ay]

theorem rises {z : ℝ × ℝ} {u k : ℝ} (hv : v ≠ 0) (hA : 0 ≤ P.A) (hx : P.A - u ≤ z.1)
    (hc : 2*P.A*u+(17*P.Δ)^2 ≤ 2*(v:ℝ)*k) :
    density v z ≤ Real.exp k * rate P v := by
  obtain ⟨x,y⟩ := z
  rw [density_eq,rate,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have vp : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  rw [← sub_le_iff_le_add,←sub_div, div_le_iff₀ (by positivity)]
  linarith only [hc,sq_nonneg y,sq_nonneg (x-P.A),mul_le_mul_of_nonneg_left hx hA]

theorem inward (hB : Fintype.card B = 16) (hd : 6 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (ω : v080436 B) (hω : ω ∈ chamber P 6 0) (i : B) :
    |(ω i).1| ≤ P.A ∧ |(ω i).2| ≤ 17*P.Δ := by
  have h := local_bounds hω.2 i
  have hz := (hω.1.1 i).2
  have hy := (hω.1.2 i).1
  simp only [hB,Nat.cast_ofNat,w478944.y,Pi.zero_apply,sub_zero,w340883] at h hz
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem outward (hB : Fintype.card B = 16) (ω : v080436 B) (hω : ω ∈ chamber P 0 h) (i : B) :
    P.A - (16*P.Δ+96+h i) ≤ (ω i).1 := by
  have u := local_bounds hω.2 i
  simp only [hB,Nat.cast_ofNat,w478944.y] at u
  linarith only [u.2]

theorem inside (hB : Fintype.card B = 16) (hr : 17*P.Δ ≤ P.R) :
    strip P.A P.Δ (Fintype.card B * (P.Δ-6)) (fun _ : B => P.A-6) ⊆
      chamber P 6 (0 : B → ℝ) := by
  intro ω hω
  have hz : P.y ω ∈ zone P 6 (0 : B → ℝ) := by
    have eq : (fun i => P.y ω i - (0 : B → ℝ) i - (P.Δ+6)) =
        fun i => P.A - 6 - (ω i).1 := by
      funext i
      simp only [w478944.y, Pi.zero_apply]
      ring
    unfold zone
    rw [Set.mem_ofPred_eq,eq, show P.Δ + 6 - 2 * 6 = P.Δ - 6 by ring]
    exact hω.2
  refine ⟨⟨hω.1,fun i => ?_⟩,hz⟩
  have h₁ := local_bounds hz i
  have h₂ := hω.1 i
  simp only [hB,Nat.cast_ofNat,w478944.y,Pi.zero_apply,sub_zero] at h₁
  constructor <;> linarith

theorem outside (P : w478944) (h : B → ℝ) :
    chamber P 0 h ⊆ strip P.A P.Δ (Fintype.card B * (P.Δ+6)) (fun i => P.A-h i) := by
  intro ω hω
  refine ⟨hω.1.1,?_⟩
  have hz := hω.2
  have eq : (fun i => P.y ω i - h i - (P.Δ+0)) =
      fun i => P.A - h i - (ω i).1 := by
    funext i
    unfold w478944.y
    ring
  change (fun i => P.y ω i - h i - (P.Δ+0)) ∈ region B (Fintype.card B * (P.Δ+6-2*0)) at hz
  rw [eq,mul_zero,sub_zero] at hz
  exact hz

end ErdosWoods.Three.Simplex
