import Three.Volume.Profile
import Three.Volume.Budget

/-!
# Two-scale parameters for the three-term rule

These are the parameters of (11) in §8 of Hexagon 2612.05329v1.
Here the old base ε is A·Ns, so dividing it by A gives exactly Ns.
The margin multiplier is δ = e/38.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Volume.Paper
open w439130 w439130.w873140 w357961
open Ambient Threshold Two

def s : Scale :=
  ⟨⟨8,8/1216,by norm_num,by norm_num⟩,e/38,by have := e_pos; positivity⟩
def D : ℕ := 38 * 1483000 * 1216
def F : ℝ := factor 809 D
def m : ℕ := size 809 D

theorem m_lower : 2^1201 ≤ m := by decide +kernel
theorem m_upper : m < 2^3163 := by decide +kernel

theorem A_upper : s.base.A ≤ 2^367 := by
  rw [← Rule.scale_cast]
  exact le_trans (show s.base.A ≤ 100000000 by norm_num [s]) Rule.scale_big

theorem ε_upper : s.base.ε ≤ 1 := by norm_num [s]
theorem δ_upper : s.δ ≤ 1 := by norm_num [s,e]
theorem width : s.base.N = 1/1216 := by norm_num [s,w560388.w816080.N]
theorem N_upper : s.base.N ≤ 1 := by rw [width]; norm_num
theorem N_lower : 1 ≤ 2^367*s.base.N := by
  rw [← Rule.scale_cast,width]
  linarith only [Rule.scale_big]

private theorem tail :
    19 * (Real.exp (-(4-1/100)^2/4) * Real.exp (1/2)) ≤ 3/4 := by
  have h : 88/3 ≤ Real.exp ((4-1/100)^2/4-1/2) := by
    calc
      (88:ℝ)/3 ≤ (271/100)^3 * (1+48/100) := by norm_num
      _ ≤ Real.exp 1 ^ 3 * Real.exp (48/100) := by
        apply mul_le_mul _ _ (by norm_num) (by positivity)
        · gcongr
          linarith only [Real.exp_one_gt_d9]
        · linarith only [Real.add_one_le_exp (48/100)]
      _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]; norm_num
  rw [← Real.exp_add,show -(4-1/100:ℝ)^2/4 + 1/2 = -((4-1/100)^2/4-1/2) by ring,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

theorem admissible (σ : ℝ) (hσ : m ≤ σ) :
    Admissible (Fintype.card (G.w036615 depth)) 2 4 e σ := by
  have h100 : (2:ℝ)^100 ≤ m := by exact_mod_cast (by decide +kernel : 2^100 ≤ m)
  have h : (1267650600228229401496703205376:ℝ) ≤ σ := by
    simpa only [show (2:ℝ)^100 = 1267650600228229401496703205376 by norm_num] using h100.trans hσ
  rw [coordinate_count]
  refine ⟨by decide,by decide,⟨e_pos,e_small⟩,⟨by norm_num,by unfold TailBudget; push_cast; exact tail⟩,?_,?_,?_⟩
  · exact le_trans (by norm_num [e]) h
  · have h1 : 100 ≤ σ := by linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h1] : 0 ≤ σ)
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
    norm_num [Geometry,parameters,radius,lengthScale,e]
    repeat' first | constructor | linarith only [h,h2,h3]
  · norm_num [parameters,radius,lengthScale,e]
    linarith only [h]

theorem mass : box 8 (1/D)/4 = quarter depth 2 4 e := by
  have d : radius (Fintype.card (G.w036615 depth)) 2 4 e = 1/D := by
    norm_num [radius,lengthScale,e,D,coordinate_count]
  have a : ((2:ℕ):ℝ)*4 = 8 := by norm_num
  unfold quarter
  rw [d,a]
  rfl

theorem gaussian_cost : 30*(8:ℝ)^2/4 ≤ ((809:ℕ):ℝ)*Real.log 2 := by
  push_cast
  linarith only [Real.log_two_gt_d9]

end ErdosWoods.Three.Volume.Paper
