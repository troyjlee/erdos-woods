import Three.Volume.Profile
import Three.Volume.Budget

/-!
# Parameters for the differentiated volume comparison

The actual Gaussian cutoff is A=6. The enlarged value 603/100=6.03
only accounts for retaining 1/50 of the box as opposed to 1/4.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Refine.Box
open w439130 w439130.w873140 w357961
open Ambient Threshold Volume Volume.Two

def s : Scale :=
  ⟨⟨6,6/912,by norm_num,by norm_num⟩,e/38,by have := e_pos; positivity⟩
def D : ℕ := 38 * 4194304 * 912
def F : ℝ := factor 459 D
def m : ℕ := size 459 D

theorem m_lower : 2^1201 ≤ m := by decide +kernel
theorem m_upper : m < 2^2794 := by decide +kernel

theorem A_upper : s.base.A ≤ 2^394 := by
  rw [← Rule.scale_cast]
  exact le_trans (show s.base.A ≤ 100000000 by norm_num [s]) Rule.scale_big

theorem ε_upper : s.base.ε ≤ 1 := by norm_num [s]
theorem δ_upper : s.δ ≤ 1 := by norm_num [s,e]
theorem width : s.base.N = 1/912 := by norm_num [s,w560388.w816080.N]
theorem N_upper : s.base.N ≤ 1 := by rw [width]; norm_num
theorem N_lower : 1 ≤ 2^394*s.base.N := by
  rw [← Rule.scale_cast,width]
  linarith only [Rule.scale_big]

theorem F_upper : F < 2^2188 := by
  unfold F
  exact_mod_cast (show factor 459 D < 2^2188 by decide +kernel)

theorem huge (σ : ℝ) (hσ : m ≤ σ) : 1267650600228229401496703205376 ≤ σ := by
  have h100 : (2:ℝ)^100 ≤ m := by exact_mod_cast (by decide +kernel : 2^100 ≤ m)
  simpa only [show (2:ℝ)^100 = 1267650600228229401496703205376 by norm_num] using h100.trans hσ

theorem admissible (σ : ℝ) (hσ : m ≤ σ) :
    Admissible (Fintype.card (G.w036615 depth)) 2 3 e σ True := by
  have h := huge σ hσ
  rw [coordinate_count]
  refine ⟨by decide,by decide,⟨e_pos,e_small⟩,⟨by norm_num,trivial⟩,?_,?_,?_⟩
  · exact le_trans (by norm_num [e]) h
  · have h1 : 100 ≤ σ := by linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h1] : 0 ≤ σ)
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
    norm_num [Geometry,parameters,radius,lengthScale,e]
    repeat' first | constructor | linarith only [h,h2,h3]
  · norm_num [parameters,radius,lengthScale,e]
    linarith only [h]

def credit : ℝ := box 6 (1/D)/50

theorem quarter_price : 4 * quarter depth 2 3 e = box 6 (1/D) := by
  have d : radius (Fintype.card (G.w036615 depth)) 2 3 e = 1/D := by
    norm_num [radius,lengthScale,e,D,coordinate_count]
  have a : ((2:ℕ):ℝ)*3 = 6 := by norm_num
  unfold quarter
  rw [d,a,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

private theorem density : Real.exp (-30*(603/100)^2/4) / 4 ≤
    Real.exp (-30*(6:ℝ)^2/4) / 50 := by
  have lb : 50/4 ≤ Real.exp (30*(603/100)^2/4 - 30*6^2/4) := by
    calc
      (50:ℝ)/4 ≤ (271/100)^2 * (1+31/100)^2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 * Real.exp (31/100)^2 := by
        gcongr
        · linarith only [Real.exp_one_gt_d9]
        · linarith only [Real.add_one_le_exp (31/100)]
      _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; norm_num
  rw [show 30*(603/100:ℝ)^2/4 - 30*6^2/4 = -30*6^2/4 - (-30*(603/100:ℝ)^2/4) by ring,
    Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at lb
  linarith only [lb]

theorem mass : box (603/100) (1/D)/4 ≤ credit := by
  unfold credit
  rw [box_eq,box_eq]
  have z := mul_le_mul_of_nonneg_right density (by positivity : 0 ≤ (((1:ℝ)/D)^2/8)^19)
  linarith only [z]

theorem gaussian_cost : 30*(603/100:ℝ)^2/4 ≤ ((459:ℕ):ℝ)*Real.log 2 := by
  push_cast
  linarith only [Real.log_two_gt_d9]

end ErdosWoods.Three.Refine.Box
