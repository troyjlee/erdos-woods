import Three.Refine.WideMass
import Three.Refine.Gaussian

/-! # Summation of the five possible nonzero tail losses -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three.Refine.Tilt
open w439130 w439130.w873140
open Volume Volume.Two Ambient Threshold
open Box (Labels count upperOnly)
open Refine.Normal (tail_tilt)

def surcharge (j : ℕ) : ℝ := if j = 0 then 2*(1683505/10000000) else 1683505/10000000
def fee (I : Finset Labels) (β : Labels) : ℝ := 2/100000 + if β ∈ I then surcharge β.1.2 else 0

theorem fee_prefix (I : Finset Labels) (hI : upperOnly I) :
    (∏ β, Real.exp (fee I β)) ≤ Real.exp (32/100000 + (I.card:ℝ)*(1683505/10000000)) := by
  have eq : ∀ β, fee I β = 2/100000 + if β ∈ I then 1683505/10000000 else 0 := by
    intro β
    by_cases hβ : β ∈ I
    · simp only [fee,surcharge,hI β hβ]
      norm_num
    · simp [fee,hβ]
  simp only [←Real.exp_sum,eq,Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,count,Finset.sum_ite_mem,Finset.univ_inter]
  norm_num

def varying (i : ℕ) : ℝ := if i < 5 then 1363491/10000000 * (11833515/10000000)^i else 0

theorem varying_nonneg (i : ℕ) : 0 ≤ varying i := by
  unfold varying; split <;> positivity

private theorem growth : Real.exp (1683505/10000000) ≤ 11833515/10000000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8316495/10000000) 10
  rw [show (1683505:ℝ)/10000000 = 1-8316495/10000000 by norm_num,Real.exp_sub,
    div_le_iff₀ (Real.exp_pos _)]
  refine Real.exp_one_lt_d9.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num)))
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem base : 1363053/10000000 * Real.exp (32/100000) ≤ 1363491/10000000 := by
  have h := Real.add_one_le_exp (-(32/100000))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem high_loss {σ : ℝ} (hs : 0 < σ) {i : ℕ} (hi : i < 5) :
    Volume.residual 1 (σ^2) (10970881/10000000*σ) *
      Real.exp (32/100000+(i:ℝ)*(1683505/10000000)) ≤ varying i := by
  refine le_trans (mul_le_mul_of_nonneg_right (tail_tilt hs) (Real.exp_pos _).le) ?_
  rw [Real.exp_add,Real.exp_nat_mul,←mul_assoc]
  simp only [varying,hi,↓reduceIte]
  exact mul_le_mul base (pow_le_pow_left₀ (Real.exp_pos _).le growth _)
    (by positivity) (by norm_num)

theorem rate :
    (∑ i ∈ Finset.range (Fintype.card Labels), varying i) ≤ 981938/1000000 := by
  norm_num [count,Finset.sum_range_succ,varying]

end ErdosWoods.Three.Refine.Tilt
