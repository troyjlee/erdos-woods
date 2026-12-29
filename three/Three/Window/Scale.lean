import Three.Simplex.Constant
import Three.Volume.Budget
import Three.Window.Numbers

/-!
# Parameters for the exact Gaussian comparison

The physical widths are N/σ = 18/125 and Δ/σ = 1/9004334.
The denominator D used in the final cost is slightly smaller.
The Gaussian density estimate below will pay for that difference.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Window.Broad
open w439130 w439130.w873140 w357961
open Ambient Volume Volume.Two

def a : ℝ := 12410991/10000000
def W : ℕ := 9004334
def apertures : ℝ × ℝ := (18/125,125/18/W)

def s : Scale :=
  ⟨⟨2*a,2*a*18/125,by norm_num [a],by norm_num [a]⟩,125/18/W,by norm_num [W]⟩
def D : ℕ := 8043459
/-- A larger comparison scale pays for all but 1/65536 of one unit of
the additive allowance, saving a factor of two in the normalization. -/
def F : ℝ := factor 59 D
def m : ℕ := size 75 D

theorem m_lower : 2^890 ≤ m := by decide +kernel
theorem m_upper : m < 2^1920 := by decide +kernel

theorem A_upper : s.base.A ≤ Bridge.scale := by
  exact le_trans (show s.base.A ≤ 100000000 by norm_num [s,a]) Rule.scale_big

theorem ε_upper : s.base.ε ≤ 1 := by norm_num [s,a]
theorem δ_upper : s.δ ≤ 1 := by norm_num [s,W]
theorem width : s.base.N = 18/125 := by norm_num [s,a,w560388.w816080.N]
theorem N_upper : s.base.N ≤ 1 := by rw [width]; norm_num
theorem N_lower : 1 ≤ (Bridge.scale:ℝ)*s.base.N := by
  rw [width]
  linarith only [Rule.scale_big]

theorem F_upper : F < 2^931 := by
  unfold F
  exact_mod_cast (show factor 59 D < 2^931 by decide +kernel)

theorem huge (σ : ℝ) (hσ : m ≤ σ) : 1267650600228229401496703205376 ≤ σ := by
  have h100 : (2:ℝ)^100 ≤ m := by exact_mod_cast (by decide +kernel : 2^100 ≤ m)
  simpa only [show (2:ℝ)^100 = 1267650600228229401496703205376 by norm_num] using h100.trans hσ

theorem admissible (σ : ℝ) (hσ : m ≤ σ) :
    Admissible (Fintype.card (G.w036615 depth)) 2 a e σ True apertures := by
  have h := huge σ hσ
  rw [coordinate_count]
  refine ⟨by decide,by decide,⟨e_pos,by norm_num [e]⟩,⟨by norm_num [a],trivial⟩,?_,?_,?_⟩
  · exact le_trans (by norm_num [e,a]) h
  · have h1 : 100 ≤ σ := by linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h1] : 0 ≤ σ)
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
    norm_num [Geometry,parameters,radius,apertures,W,e,a]
    repeat' first | constructor | linarith only [h,h2,h3]
  · norm_num [apertures,lengthScale,W,e,a]

def surplus : ℝ := ((1273/1000)^16 * Simplex.boost) * box (2*a) (1/W)*18062/1000000

theorem quarter_price : 4 * quarter depth 2 a e apertures = box (2*a) (1/W) := by
  have d : radius (Fintype.card (G.w036615 depth)) 2 a e apertures = 1/W := by
    norm_num [radius,apertures,W]
  unfold quarter
  rw [d,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

theorem reserved_mass : (1+1/65536)*(box (2*a) (1/D)/4) ≤ surplus := by
  unfold surplus
  rw [box_eq,box_eq]
  have rat : (1+1/65536)*((((1:ℝ)/D)^2/8)^16/4) ≤ ((1273/1000)^16 * Simplex.boost) * (((1:ℝ)/W)^2/8)^16*18062/1000000 := by
    norm_num [D,W,Simplex.boost,Simplex.pooledCost,Simplex.sectionCost,
      Finset.sum_range_succ,Nat.choose,Nat.factorial]
  have z := mul_le_mul_of_nonneg_left rat (Real.exp_pos (-27*(2*a)^2/4)).le
  linarith only [z]

theorem gaussian_cost : 27*(2*a)^2/4 ≤ ((60:ℕ):ℝ)*Real.log 2 := by
  norm_num [a]
  linarith only [Real.log_two_gt_d9]

end ErdosWoods.Three.Window.Broad
