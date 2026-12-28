import Three.Simplex.Factor

/-! # Explicit lower bound on the density times a coordinate area -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944)

theorem lower_constant {P : w478944} {σ i m r : ℝ} {v : ℝ≥0}
    (hs : 0 < σ) (hi : 1 ≤ i) (hv : (v:ℝ) = i * σ^2)
    (hA : P.A = m * σ) (hr : r = P.Δ / σ)
    (hd : 6000000 ≤ P.Δ) (hu : 1000000 * P.Δ ≤ σ) (hm : P.A ≤ 3*σ) :
    1273/1000 * (Real.exp (-m^2/(2*i)) * r^2/(8*i)) ≤
      rate P v * (P.Δ - 20) * (P.Δ - 20) := by
  have hip : 0 < i := by linarith
  have vp : 0 < (v:ℝ) := by rw [hv]; positivity
  have hp := Real.pi_pos
  have hδ : 0 < P.Δ := by linarith
  have h₀ : (2*P.A*P.Δ+1025*P.Δ^2)/(2*(v:ℝ)) ≤ 1/10000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hv]
    linarith only [mul_le_mul_of_nonneg_right hm hδ.le,
      mul_le_mul_of_nonneg_right hu hs.le, pow_le_pow_left₀ (by positivity) hu 2,
      mul_le_mul_of_nonneg_right hi (sq_nonneg σ),sq_nonneg σ]
  have ht : 9999/10000 ≤ Real.exp (-(2*P.A*P.Δ+1025*P.Δ^2)/(2*(v:ℝ))) := by
    rw [neg_div]
    linarith only [h₀, Real.add_one_le_exp (-((2*P.A*P.Δ+1025*P.Δ^2)/(2*(v:ℝ))))]
  have key : 1273/1000 * (2 * Real.pi) * P.Δ^2 ≤
      8 * Real.exp (-(2*P.A*P.Δ+1025*P.Δ^2)/(2*(v:ℝ))) * (P.Δ-20)^2 := by
    linarith only [hd, mul_le_mul_of_nonneg_left hd hδ.le,
      mul_le_mul_of_nonneg_right ht (sq_nonneg (P.Δ-20)),
      mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (sq_nonneg P.Δ)]
  have eA : -((P.A+P.Δ)^2+(32*P.Δ)^2)/(2*(v:ℝ)) =
      -m^2/(2*i) + -(2*P.A*P.Δ+1025*P.Δ^2)/(2*(v:ℝ)) := by
    rw [hA,hv]
    field_simp
    ring
  rw [rate,eA,Real.exp_add,hr,hv]
  rw [hv] at key
  field_simp at key ⊢
  linarith only [key]

end ErdosWoods.Three.Simplex
