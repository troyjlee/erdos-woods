import Three.Volume.Profile
import Three.Volume.Budget

/-!
# Parameters for the wider volume comparison

The physical widths are N/σ = 1/54 and Δ/σ = 1/8000000000.
The denominator D used in the final cost is slightly smaller.
The Gaussian density estimate below will pay for that difference.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Refine.Wide
open w439130 w439130.w873140 w357961
open Ambient Threshold Volume Volume.Two

def a : ℝ := 3153/1000
def W : ℕ := 8000000000
def apertures : ℝ × ℝ := (1/54,54/W)

def s : Scale :=
  ⟨⟨2*a,2*a/54,by norm_num [a],by norm_num [a]⟩,54/W,by norm_num [W]⟩
def D : ℕ := 8000000000
def F : ℝ := factor 502 D
def m : ℕ := size 502 D

theorem m_lower : 2^1201 ≤ m := by decide +kernel
theorem m_upper : m < 2^2603 := by decide +kernel

theorem A_upper : s.base.A ≤ 2^231 := by
  rw [← Rule.scale_cast]
  exact le_trans (show s.base.A ≤ 100000000 by norm_num [s,a]) Rule.scale_big

theorem ε_upper : s.base.ε ≤ 1 := by norm_num [s,a]
theorem δ_upper : s.δ ≤ 1 := by norm_num [s,W]
theorem width : s.base.N = 1/54 := by norm_num [s,a,w560388.w816080.N]
theorem N_upper : s.base.N ≤ 1 := by rw [width]; norm_num
theorem N_lower : 1 ≤ 2^231*s.base.N := by
  rw [← Rule.scale_cast,width]
  linarith only [Rule.scale_big]

theorem F_upper : F < 2^1996 := by
  unfold F
  exact_mod_cast (show factor 502 D < 2^1996 by decide +kernel)

theorem huge (σ : ℝ) (hσ : m ≤ σ) : 1267650600228229401496703205376 ≤ σ := by
  have h100 : (2:ℝ)^100 ≤ m := by exact_mod_cast (by decide +kernel : 2^100 ≤ m)
  simpa only [show (2:ℝ)^100 = 1267650600228229401496703205376 by norm_num] using h100.trans hσ

theorem admissible (σ : ℝ) (hσ : m ≤ σ) :
    Admissible (Fintype.card (G.w036615 depth)) 2 a e σ True apertures := by
  have h := huge σ hσ
  rw [coordinate_count]
  refine ⟨by decide,by decide,⟨e_pos,e_small⟩,⟨by norm_num [a],trivial⟩,?_,?_,?_⟩
  · exact le_trans (by norm_num [e,a]) h
  · have h1 : 100 ≤ σ := by linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h1] : 0 ≤ σ)
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
    norm_num [Geometry,parameters,radius,apertures,W,e,a]
    repeat' first | constructor | linarith only [h,h2,h3]
  · norm_num [apertures,lengthScale,W,e,a]

def credit : ℝ := (5/4)^16 * box (2*a) (1/W)/125

theorem quarter_price : 4 * quarter depth 2 a e apertures = box (2*a) (1/W) := by
  have d : radius (Fintype.card (G.w036615 depth)) 2 a e apertures = 1/W := by
    norm_num [radius,apertures,W]
  unfold quarter
  rw [d,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

theorem mass : box (2*a) (1/D)/4 ≤ credit := by
  unfold credit
  rw [box_eq,box_eq]
  have rat : (((1:ℝ)/D)^2/8)^16/4 ≤ (5/4)^16 * (((1:ℝ)/W)^2/8)^16/125 := by
    norm_num [D,W]
  have z := mul_le_mul_of_nonneg_left rat (Real.exp_pos (-27*(2*a)^2/4)).le
  linarith only [z]

theorem gaussian_cost : 27*(2*a)^2/4 ≤ ((502:ℕ):ℝ)*Real.log 2 := by
  norm_num [a]
  linarith only [Real.log_two_gt_d9]

end ErdosWoods.Three.Refine.Wide
