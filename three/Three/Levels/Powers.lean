import Three.Levels.Frame

/-!
# Power comparisons for the arithmetic construction

In place of requiring Q^52428800 ≤ t, use the precision inequality
637³ Q^33 ≤ t^3. The comparison of the two level errors needs
2 · 792 · 256 ≤ 637². The same choice bounds the 52428800 Q^66 nodes
by t^6. All logarithmic comparisons use log J ≤ t.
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
theorem price_bound : 262144 * (Q:ℝ)^33 ≤ t^3 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (262144:ℝ) ≤ 258474853) (by positivity)).trans h.prec

theorem precision : 637 * (Q:ℝ)^11 ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h.ht.pos.le
  refine le_trans ?_ h.prec
  rw [mul_pow, ←pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem qpow {r : ℕ} (hr : r ≤ 11) : (Q:ℝ)^r ≤ t :=
  (pow_le_pow_right₀ h.q1 hr).trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 637)).trans h.precision)

theorem nodes : 52428800*(Q:ℝ)^66 ≤ t^6 := by
  rw [show (6:ℕ) = 3*2 by decide, pow_mul t]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.prec 2)
  rw [mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num : (52428800:ℝ) ≤ 258474853^2) (by positivity)

theorem q28 : (Q:ℝ)^28 ≤ t^3 := by
  calc
    _ ≤ (Q:ℝ)^(11*3) := pow_le_pow_right₀ h.q1 (by decide)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem q61 : (Q:ℝ)^61 ≤ t^6 :=
  calc (Q:ℝ)^61 ≤ (Q:ℝ)^(11*6) := pow_le_pow_right₀ h.q1 (by decide)
       _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _

theorem seven : 7*(Q:ℝ)^60 ≤ t^6 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 6)
  rw [mul_pow,←pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h.q1 (by decide))
    (by positivity) (by positivity)

theorem q60 : (Q:ℝ)^60 ≤ t^6 :=
  (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 7)).trans h.seven

theorem lam : t^40 ≤ (S.lam:ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
theorem lam_upper : (S.lam:ℝ) ≤ t^41 := by
  rw [h.num.lam,pow_succ _ 40]
  have ht := h.ht.one
  have h1 : 1 ≤ t^40 := one_le_pow₀ ht
  calc
    _ ≤ t^40 + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
    _ ≤ t^40 * 2 := by linarith only [h1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h.huge]) (zero_le_one.trans h1)

theorem log_exp : Real.exp (-t) ≤ J⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ h.ht.Jpos ((Real.exp_log h.ht.Jpos).symm.le.trans (Real.exp_le_exp.2 h.ht.logJ))

theorem rpow16 {r k : ℕ} (hr : r*16 ≤ 100*k) :
    t^r ≤ J^((k:ℝ)/16) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show ((k:ℝ)/16)*(16:ℕ) = k by push_cast; ring,Real.rpow_natCast]
  exact le_trans (by rw [←pow_mul,←pow_mul]; exact pow_le_pow_right₀ h.ht.one hr)
    (pow_le_pow_left₀ (by positivity) h.ht.height k)

theorem root : t^6 ≤ J^(1/16:ℝ) := by simpa using h.rpow16 (r:=6) (k:=1) (by decide)
theorem root_twice : 2*t^6 ≤ J^(1/16:ℝ) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (1/16:ℝ)*(16:ℕ) = 1 by norm_num, Real.rpow_one, mul_pow, ←pow_mul]
  have h2 : (2:ℝ)^16 ≤ t := (by norm_num : (2:ℝ)^16 ≤ 10^100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ h.ht.one (by decide)).trans h.ht.height

theorem rank : t^41 ≤ J^(7/16:ℝ) := by simpa using h.rpow16 (r:=41) (k:=7) (by decide)
theorem tall : 12*(t^49)^2 ≤ J := by
  have ht := h.ht.pos
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num) h.huge : 12 ≤ t)
      (sq_nonneg (t^49))) ?_
  rw [←pow_mul, ←pow_succ']
  exact (pow_le_pow_right₀ h.ht.one (by decide)).trans h.ht.height

theorem capacity : (Q:ℝ)^60 * t^49 ≤ J^(20/40:ℝ) * t^6 := by
  have he : t ^ 49 ≤ J^(20/40:ℝ) := by
    norm_num
    have ha := h.rpow16 (r:=49) (k:=8) (by decide)
    norm_num at ha
    exact ha
  rw [mul_comm]
  exact mul_le_mul he h.q60 (by positivity) (Real.rpow_nonneg h.ht.Jpos.le _)

theorem pow_root {r : ℕ} (hr : r ≤ 6) : t^r ≤ J^(1/16:ℝ) :=
  (pow_le_pow_right₀ h.ht.one hr).trans h.root

theorem lam_rpow : (S.lam:ℝ) ≤ J^(7/16:ℝ) :=
  h.lam_upper.trans h.rank

theorem lam2 : (S.lam:ℝ)^2*(1000*t^2) ≤ J^(14/16:ℝ) := by
  have ht := h.ht.pos
  have hl : (S.lam:ℝ) ≤ 2 * t^40 := by
    rw [h.num.lam]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ t^40 by positivity),one_le_pow₀ (n:=40) h.ht.one]
  refine le_trans (show (S.lam:ℝ)^2*(1000*t^2) ≤ 4000 * t^82 by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.lam.2) hl 2) (by positivity)) ?_
    exact le_of_eq (by ring)) ?_
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (14/16:ℝ)*(16:ℕ) = (↑(14:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow, ←pow_mul]
  have h4 : (4000:ℝ)^16 ≤ t := (by norm_num : (4000:ℝ)^16 ≤ 10^100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h4 (by positivity)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 14)
  rw [← pow_succ', ←pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

end Parameters

end ErdosWoods.Three.Levels
