import OrdersReserveRange

/-! # Concentration and centering error on a common subsequence -/
set_option maxRecDepth 13000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Sweep.Tensor Palette.Instructions
variable {H W : ℝ} {K : Type} [Field K] [NumberField K]

def bound (K : Type) [Field K] [NumberField K] (l : ℕ) :=
  (4*(finrank ℚ K:ℝ)+2)*l^7

def loss (K : Type) [Field K] [NumberField K] (l : ℕ) :=
  (8*(finrank ℚ K:ℝ)+5)/l

theorem loss_tendsto (K : Type) [Field K] [NumberField K] :
    Tendsto (loss K) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem concentrated (hl : (1:ℝ) ≤ l) (h : G = l^8)
    (hH : 2*H^2 ≤ (l:ℝ)) (he : (G:ℝ)^5700 ≤ exp (l/4)) :
    smallTail G H (precision l) (deficit l) ≤ 1/(G:ℝ)^200 := by
  have hl₀ : (0:ℝ) < l := by linarith
  have hg₀ : (1:ℝ) ≤ G := by rw [h,Nat.cast_pow];exact one_le_pow₀ hl
  have hg : (0:ℝ) < G := by linarith
  have hl' : (l:ℝ)^4 ≤ G := by rw [h,Nat.cast_pow];exact power_le hl (by decide)
  have hy : (G:ℝ)*(precision l * H)^2 - precision l*deficit l = H^2-l := by
    rw [h,Nat.cast_pow,precision,deficit];field_simp
  rw [smallTail,hy,precision,one_div,div_inv_eq_mul]
  have hx := exp_le_exp.mpr (show H^2-(l:ℝ) ≤ -(l/4:ℝ) by linarith only [hH,hl])
  rw [exp_neg,←one_div] at hx
  calc
    _ ≤ 1/(G:ℝ)^5700 * G := by gcongr; exact hx.trans (one_div_le_one_div_of_le
        (by positivity) he)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),
        one_mul,←pow_succ']
      exact power_le hg₀ (by decide)

theorem spread_bound (hl : (10:ℝ) ≤ l) (h : G = l^8)
    (hH : 2*H^2 ≤ (l:ℝ)) (he : (G:ℝ)^5700 ≤ exp (l/4))
    (hK : (finrank ℚ K:ℝ) ≤ G) (hw : W ≤ (G:ℝ)^104) :
    spread G H (precision l) (deficit l) (limitRate K W (depth G) G)
      (startupLoss K (margin l)) 1 ≤ bound K l := by
  have hl₁ : (1:ℝ) ≤ l := by linarith
  have hg₁ : (1:ℝ) ≤ G := by rw [h,Nat.cast_pow];exact one_le_pow₀ hl₁
  have hg₀ : (0:ℝ) < G := by linarith
  have hlg : (l:ℝ) ≤ G := by rw [h,Nat.cast_pow];simpa using power_le hl₁ (by decide : 1 ≤ 8)
  have hδ := concentrated hl₁ h hH he
  let δ := smallTail G H (precision l) (deficit l)
  have hd : 0 ≤ δ := by unfold δ smallTail precision;positivity
  have hd' : δ ≤ 1 := hδ.trans
    ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hg₁)).trans (by norm_num))
  have h₁ : δ * limitRate K W (depth G) G ≤ 1 := by
    have hg₂ : (2:ℝ) ≤ G := by linarith
    have ht : W + G*depth G ≤ (G:ℝ)^105 := by
      have hx : G*depth G ≤ (G:ℝ)^104 := absorb hg₁ (by decide) le_rfl
      linarith only [hw,hx,absorb hg₁ (by decide : 104+1 ≤ 105) hg₂]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (finrank ℚ K))) hd) ?_
    calc
      _ ≤ 1/(G:ℝ)^200 * (G * (G:ℝ)^105) := by gcongr
      _ ≤ _ := by
        rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
        exact absorb hg₁ (by decide) le_rfl
  have h₂ : (deficit l + δ) * startupLoss K (margin l) ≤
      4*(finrank ℚ K:ℝ)*l^7 := by
    have ha : deficit l + δ ≤ 2*(l:ℝ)^5 := by
      unfold deficit;linarith only [hd',one_le_pow₀ (n:=5) hl₁]
    have hb : margin l + 10 ≤ 2*(l:ℝ)^2 := by
      unfold margin;linarith only [hl,power_le hl₁ (by decide : 1 ≤ 2)]
    unfold startupLoss
    have hn : 0 ≤ margin l := by unfold margin; positivity
    calc
      _ ≤ 2*(l:ℝ)^5 * (finrank ℚ K * (2*(l:ℝ)^2)) := by gcongr
      _ = _ := by ring
  change 1+(deficit l+δ)*_ + δ*_ ≤ _
  unfold bound
  linarith only [h₁,h₂,one_le_pow₀ (n:=7) hl₁]

#print axioms spread_bound
end ErdosWoods.Comparison.Orders.Tree.Tuning
