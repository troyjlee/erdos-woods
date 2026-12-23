import Three.Refine.NormalFees
import Three.Refine.Gaussian

/-! # Summation of the five possible nonzero tail losses -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three.Refine.Normal
open w439130 w439130.w873140
open Volume Volume.Two Ambient Threshold
open Box (Labels count)

def varying (i : ℕ) : ℝ := if i < 5 then 1301/10000 * (12000/10000)^i else 0

theorem varying_nonneg (i : ℕ) : 0 ≤ varying i := by
  unfold varying; split <;> positivity

private theorem growth : Real.exp (18144/100000) ≤ 12000/10000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 81856/100000) 10
  rw [show (18144:ℝ)/100000 = 1-81856/100000 by norm_num,Real.exp_sub,
    div_le_iff₀ (Real.exp_pos _)]
  refine Real.exp_one_lt_d9.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num)))
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem base : 130/1000 * Real.exp (34/100000) ≤ 1301/10000 := by
  have h := Real.add_one_le_exp (-(34/100000))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem high_loss {σ : ℝ} (hs : 0 < σ) {i : ℕ} (hi : i < 5) :
    Volume.residual 1 (σ^2) (112713/100000*σ) *
      Real.exp (34/100000+(i:ℝ)*(18144/100000)) ≤ varying i := by
  refine le_trans (mul_le_mul_of_nonneg_right (tail_one hs) (Real.exp_pos _).le) ?_
  rw [Real.exp_add,Real.exp_nat_mul,←mul_assoc]
  simp only [varying,hi,↓reduceIte]
  exact mul_le_mul base (pow_le_pow_left₀ (Real.exp_pos _).le growth _)
    (by positivity) (by norm_num)

theorem rate :
    (∑ i ∈ Finset.range (Fintype.card Labels), varying i) ≤ 31/32 := by
  norm_num [count,Finset.sum_range_succ,varying]

end ErdosWoods.Three.Refine.Normal
