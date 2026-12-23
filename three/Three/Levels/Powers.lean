import Three.Levels.Frame

/-!
# Power comparisons for the arithmetic construction

In place of requiring Q^200 ≤ t, use the precision inequality
2^60 Q^54 ≤ t^3. In particular the number Q^122 of nodes is at most
t^7. All logarithmic comparisons use log J ≤ t.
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
theorem precision : 1048576 * (Q:ℝ)^18 ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h.ht.pos.le
  rw [mul_pow, ← pow_mul]
  norm_num
  exact h.prec

theorem price_bound : 512 * (Q:ℝ)^54 ≤ t^3 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (512:ℝ) ≤ 1152921504606846976)
    (by positivity : (0:ℝ) ≤ (Q:ℝ)^54)).trans h.prec

theorem qpow {r : ℕ} (hr : r ≤ 18) : (Q:ℝ)^r ≤ t :=
  (pow_le_pow_right₀ h.q1 hr).trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 1048576)).trans h.precision)

theorem nodes : (Q:ℝ)^122 ≤ t^7 :=
  calc (Q:ℝ)^122 ≤ (Q:ℝ)^(18*7) := pow_le_pow_right₀ h.q1 (by decide)
       _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow le_rfl) _

theorem q28 : (Q:ℝ)^28 ≤ t^3 := by
  calc
    _ ≤ (Q:ℝ)^(14*3) := pow_le_pow_right₀ h.q1 (by decide)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem q61 : (Q:ℝ)^61 ≤ t^4 :=
  calc (Q:ℝ)^61 ≤ (Q:ℝ)^(16*4) := pow_le_pow_right₀ h.q1 (by decide)
       _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem q60 : (Q:ℝ)^60 ≤ t^4 :=
  (pow_le_pow_right₀ h.q1 (by decide : 60 ≤ 61)).trans h.q61

theorem seven : 7*(Q:ℝ)^60 ≤ t^4 := by
  refine le_trans ?_ h.q61
  rw [pow_succ' _ 60]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.q100]) (by positivity)

theorem lam : t^51 ≤ (S.lam:ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
theorem lam_upper : (S.lam:ℝ) ≤ t^52 := by
  rw [h.num.lam,pow_succ _ 51]
  have ht := h.ht.one
  have h1 : 1 ≤ t^51 := one_le_pow₀ ht
  calc
    _ ≤ t^51 + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    _ ≤ t^51 * 2 := by linarith only [h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h.huge]) (zero_le_one.trans h1)

theorem log_exp : Real.exp (-t) ≤ J⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ h.ht.Jpos ((Real.exp_log h.ht.Jpos).symm.le.trans (Real.exp_le_exp.2 h.ht.logJ))

theorem rpow20 {r k : ℕ} (hr : r*20 ≤ 155*k) :
    t^r ≤ J^((k:ℝ)/20) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show ((k:ℝ)/20)*(20:ℕ) = k by push_cast; ring,Real.rpow_natCast]
  exact le_trans (by rw [←pow_mul,←pow_mul]; exact pow_le_pow_right₀ h.ht.one hr)
    (pow_le_pow_left₀ (by positivity) h.ht.height k)

theorem root : t^7 ≤ J^(1/20:ℝ) := by simpa using h.rpow20 (r:=7) (k:=1) (by decide)
theorem root_twice : 2*t^7 ≤ J^(1/20:ℝ) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (1/20:ℝ)*(20:ℕ) = 1 by norm_num, Real.rpow_one, mul_pow, ←pow_mul]
  have h2 : (2:ℝ)^20 ≤ t := (by norm_num : (2:ℝ)^20 ≤ 10^100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ h.ht.one (by decide)).trans h.ht.height

theorem rank : t^52 ≤ J^(7/20:ℝ) := by simpa using h.rpow20 (r:=52) (k:=7) (by decide)
theorem tall : t^69 ≤ J^(9/20:ℝ) := by simpa using h.rpow20 (r:=69) (k:=9) (by decide)

theorem capacity : t^73 ≤ J^(19/40:ℝ) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (19/40:ℝ)*(40:ℕ) = (↑(19:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 19)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

theorem pow_root {r : ℕ} (hr : r ≤ 7) : t^r ≤ J^(1/20:ℝ) :=
  (pow_le_pow_right₀ h.ht.one hr).trans h.root

theorem lam_rpow : (S.lam:ℝ) ≤ J^(7/20:ℝ) :=
  h.lam_upper.trans h.rank

theorem lam2 : (S.lam:ℝ)^2*t^3 ≤ J^(14/20:ℝ) :=
  calc
    _ ≤ (t^52)^2 * t^3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (S.lam.2) h.lam_upper 2) (pow_nonneg h.ht.pos.le _)
    _ = t^107 := by ring
    _ ≤ J^(14/20:ℝ) := by simpa using h.rpow20 (r:=107) (k:=14) (by decide)

end Parameters

end ErdosWoods.Three.Levels
