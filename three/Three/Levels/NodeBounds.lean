import Three.Levels.Nodes
import P.M04019

/-!
# The local error in both translation directions

The number of nodes can be larger than t, but is at most J. Splitting
the exponential gap into two factors exp(-t) still pays for all nodes.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

namespace Parameters
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ} (h : Parameters S J t Q)




include h

theorem count : ((frame S J t Q).k : ℝ) ≤ t ^ 7 := by
  simpa [frame] using h.nodes

theorem angle {x : ℝ} (hx : x ≤ -t^2) :
    ((frame S J t Q).k : ℝ) * Real.exp x ≤ (frame S J t Q).π := by
  have hJ := h.ht.Jpos
  have h1 : 1 ≤ J := h.ht.one.trans h.ht.tJ
  have hk : ((frame S J t Q).k : ℝ) ≤ J :=
    h.count.trans ((pow_le_pow_right₀ h.ht.one (by decide : 7 ≤ 151)).trans h.ht.height)
  have he : Real.exp x ≤ J⁻¹ * J⁻¹ := by
    refine le_trans ?_ (mul_self_le_mul_self (Real.exp_nonneg _) h.log_exp)
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : 2 ≤ t := by linarith only [h.huge]
    nlinarith only [hx, mul_le_mul_of_nonneg_left h2 h.ht.pos.le]
  calc
    _ ≤ J * (J⁻¹ * J⁻¹) := mul_le_mul hk he (Real.exp_nonneg _) hJ.le
    _ = J⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
    _ ≤ J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- The smaller sample uses the square root estimate of Project 11, P.M04019. -/
theorem node_precision (hN : (frame S J t Q).w919035) :
    let K := frame S J t Q
    K.w717789 51 + 1 + K.level.lam * √(((2:ℕ):ℝ) / K.k) ≤ 2 * K.w717789 51 := by
  set K := frame S J t Q
  have hk : (K.k : ℝ) = (K.Q : ℝ) ^ 104 := by simp [K, frame]
  have w605702 : (K.Q : ℝ) ^ 61 ≤ K.w014017 :=
    h.q61.trans ((pow_le_pow_right₀ h.ht.one (by decide : 4 ≤ 51)).trans h.lam)
  have one : 1 ≤ K.w717789 61 := (one_le_div (hN.w108856 61)).2 w605702
  have u := hN.w057182 (by decide : 51 < 60)
  have v := hN.w216088 (by decide : 60 ≤ 61)
  have hQ := hN.w108856 102
  have w264636 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 51) :=
    div_pos one_pos (mul_pos (by norm_num) (hN.w108856 51))
  have hq : ((2:ℕ) : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 51)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 51)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 102) by ring, hk,
      div_le_div_iff₀ (hN.w108856 104) (mul_pos (by norm_num) hQ)]
    calc ((2:ℕ) : ℝ) * (100 * (K.Q : ℝ) ^ 102) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 102) :=
          mul_le_mul hN.w553468 (mul_le_mul_of_nonneg_right hN.w768790 hQ.le)
            (mul_pos (by norm_num) hQ).le hN.w955518.le
      _ = 1 * (K.Q : ℝ) ^ 104 := by ring
  have hs : √(((2:ℕ) : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 51) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq w264636.le)
  have hl : K.level.lam * √(((2:ℕ) : ℝ) / K.k) ≤ K.w717789 51 / 10 := by
    calc K.level.lam * √(((2:ℕ) : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 51)) :=
          mul_le_mul_of_nonneg_left hs hN.w355061.le
      _ = K.w717789 51 / 10 := by simp only [w444176.w717789]; ring
  linarith only [one,u,v,hl]

end Parameters

end ErdosWoods.Three.Levels
