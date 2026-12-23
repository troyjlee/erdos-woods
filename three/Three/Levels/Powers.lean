import Three.Levels.Frame

/-!
# Power comparisons for the arithmetic construction

In place of requiring Q^200 ≤ t, use the precision inequality
512 Q^66 ≤ t^3. In particular the number Q^122 of nodes is at most
t^6. All logarithmic comparisons use log J ≤ t.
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

theorem huge : 4000 ≤ t := le_trans (by norm_num) h.ht.huge
theorem height : 4000 ≤ J := h.huge.trans h.ht.tJ
theorem q100 : (100:ℝ) ≤ Q := by exact_mod_cast h.hQ
theorem q1 : (1:ℝ) ≤ Q := by linarith only [h.q100]
theorem qpow {r : ℕ} (hr : r ≤ 22) : (Q:ℝ)^r ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) h.ht.pos.le
  rw [← pow_mul]
  exact (pow_le_pow_right₀ h.q1 (by omega : r * 3 ≤ 66)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 512)).trans h.prec)

theorem nodes : (Q:ℝ)^122 ≤ t^6 :=
  calc (Q:ℝ)^122 ≤ (Q:ℝ)^(22*6) := pow_le_pow_right₀ h.q1 (by decide)
       _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow le_rfl) _

theorem q61 : (Q:ℝ)^61 ≤ t^3 :=
  calc (Q:ℝ)^61 ≤ (Q:ℝ)^(22*3) := pow_le_pow_right₀ h.q1 (by decide)
       _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow le_rfl) _

theorem q60 : (Q:ℝ)^60 ≤ t^3 :=
  (pow_le_pow_right₀ h.q1 (by decide : 60 ≤ 61)).trans h.q61

theorem seven : 7*(Q:ℝ)^60 ≤ t^3 := by
  refine le_trans ?_ h.q61
  rw [pow_succ' _ 60]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.q100]) (by positivity)

theorem lam : t^53 ≤ (S.lam:ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
theorem lam_upper : (S.lam:ℝ) ≤ t^54 := by
  rw [h.num.lam,pow_succ _ 53]
  have ht := h.ht.one
  have h1 : 1 ≤ t^53 := one_le_pow₀ ht
  calc
    _ ≤ t^53 + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    _ ≤ t^53 * 2 := by linarith only [h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h.huge]) (zero_le_one.trans h1)

theorem log_exp : Real.exp (-t) ≤ J⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ h.ht.Jpos ((Real.exp_log h.ht.Jpos).symm.le.trans (Real.exp_le_exp.2 h.ht.logJ))

theorem root : t^12 ≤ J^(1/20:ℝ) := by
  have hp : (t^12)^20 ≤ J := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ h.ht.one (by decide : 12*20 ≤ 248)).trans h.ht.height
  have ht := h.ht.pos
  calc
    t^12 = ((t^12)^20)^((20:ℕ):ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J^((20:ℕ):ℝ)⁻¹ := by gcongr
    _ = J^(1/20:ℝ) := by norm_num

theorem rank : t^62 ≤ J^(1/4:ℝ) := by
  have hp : (t^62)^4 ≤ J := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ h.ht.one (by decide : 62*4 ≤ 248)).trans h.ht.height
  have ht := h.ht.pos
  calc
    t^62 = ((t^62)^4)^((4:ℕ):ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J^((4:ℕ):ℝ)⁻¹ := by gcongr
    _ = J^(1/4:ℝ) := by norm_num

theorem tall : t^70 ≤ J^(3/10:ℝ) := by
  have ht := h.ht.pos
  have hx : t^70 ≤ (t^12)^6 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ h.ht.one (by decide)
  refine hx.trans ((pow_le_pow_left₀ (by positivity) h.root 6).trans_eq ?_)
  rw [←Real.rpow_mul_natCast h.ht.Jpos.le]
  norm_num

theorem nodes_large : (Q:ℝ)^182 * t^61 ≤ J^(3/10:ℝ) := by
  have ht := h.ht.pos
  have hq : (Q:ℝ)^182 ≤ t^9 := by
    refine le_trans (pow_le_pow_right₀ h.q1 (by decide : 182 ≤ 22 * 9)) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (h.qpow le_rfl) _
  calc
    _ ≤ t^9 * t^61 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = t^70 := by rw [← pow_add]
    _ ≤ _ := h.tall

theorem pow_root {r : ℕ} (hr : r ≤ 12) : t^r ≤ J^(1/20:ℝ) :=
  (pow_le_pow_right₀ h.ht.one hr).trans h.root

theorem lam_rpow : (S.lam:ℝ)*t ≤ J^(1/4:ℝ) := by
  have ht := h.ht.pos
  calc
    _ ≤ t^54*t := mul_le_mul_of_nonneg_right h.lam_upper ht.le
    _ ≤ t^62 := by rw [← pow_succ]; exact pow_le_pow_right₀ h.ht.one (by decide)
    _ ≤ _ := h.rank

theorem lam2 : (S.lam:ℝ)*t^2 ≤ J^(1/4:ℝ) := by
  calc
    _ ≤ t^54*t^2 := mul_le_mul_of_nonneg_right h.lam_upper (sq_nonneg _)
    _ ≤ t^62 := by rw [← pow_add]; exact pow_le_pow_right₀ h.ht.one (by decide)
    _ ≤ _ := h.rank

end Parameters

end ErdosWoods.Three.Levels
