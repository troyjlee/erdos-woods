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
  simpa [frame] using (h.nodes.trans (pow_le_pow_right₀ h.ht.one (by decide : 6 ≤ 7)))

theorem angle {x : ℝ} (hx : x ≤ -t^2) :
    ((frame S J t Q).k : ℝ) * Real.exp x ≤ (frame S J t Q).π := by
  have hJ := h.ht.Jpos
  have h1 : 1 ≤ J := h.ht.one.trans h.ht.tJ
  have hk : ((frame S J t Q).k : ℝ) ≤ J :=
    h.count.trans ((pow_le_pow_right₀ h.ht.one (by decide : 7 ≤ 149)).trans h.ht.height)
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
    K.rowRadius 33 + 1 + K.level.lam * √(((2:ℕ):ℝ) / K.k) ≤ 2 * K.rowRadius 33 := by
  set K := frame S J t Q
  have hk : (K.k : ℝ) = 52428800 * (K.Q : ℝ) ^ 66 := by simp [K, frame]
  have w605702 : (K.Q : ℝ) ^ 61 ≤ K.w014017 :=
    h.q61.trans ((pow_le_pow_right₀ h.ht.one (by decide : 6 ≤ 51)).trans h.lam)
  have one : 1 ≤ K.w717789 61 := (one_le_div (hN.w108856 61)).2 w605702
  have u : 100 * K.w717789 60 ≤ K.rowRadius 33 := by
    have hQ : (51200:ℝ) ≤ K.Q := by exact_mod_cast (show 51200 ≤ K.Q from le_trans (by decide) hN.largeQ)
    have hc := (mul_le_mul_of_nonneg_right hQ (hN.w978070 60).le).trans_eq (hN.w716782 59)
    unfold w444176.rowRadius
    linarith only [hc,hN.w216088 (by decide : 33 ≤ 59)]
  have v := hN.w216088 (by decide : 60 ≤ 61)
  have hQ := hN.w108856 66
  have w264636 : (0 : ℝ) < 1 / (5120 * (K.Q : ℝ) ^ 33) :=
    div_pos one_pos (mul_pos (by norm_num) (hN.w108856 33))
  have hq : ((2:ℕ) : ℝ) / K.k ≤ (1 / (5120 * (K.Q : ℝ) ^ 33)) ^ 2 := by
    rw [show (1 / (5120 * (K.Q : ℝ) ^ 33)) ^ 2 = 1 / (26214400 * (K.Q : ℝ) ^ 66) by ring, hk,
      div_le_div_iff₀ (mul_pos (by norm_num) hQ) (mul_pos (by norm_num) hQ)]
    push_cast
    exact le_of_eq (by ring)
  have hs : √(((2:ℕ) : ℝ) / K.k) ≤ 1 / (5120 * (K.Q : ℝ) ^ 33) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq w264636.le)
  have hl : K.level.lam * √(((2:ℕ) : ℝ) / K.k) ≤ K.rowRadius 33 / 10 := by
    calc K.level.lam * √(((2:ℕ) : ℝ) / K.k) ≤ K.level.lam * (1 / (5120 * (K.Q : ℝ) ^ 33)) :=
          mul_le_mul_of_nonneg_left hs hN.w355061.le
      _ = K.rowRadius 33 / 10 := by simp only [w444176.rowRadius,w444176.w717789]; ring
  linarith only [one,u,v,hl]

end Parameters

end ErdosWoods.Three.Levels
