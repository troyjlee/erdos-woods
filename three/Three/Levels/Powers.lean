import Three.Levels.Frame

/-!
# Power comparisons for the arithmetic construction

In place of requiring Q^52428800 ≤ t, use the precision inequality
2^30 Q^33 ≤ t^3. In particular the number 52428800 Q^66 of nodes is at most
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
theorem price_bound : 262144 * (Q:ℝ)^33 ≤ t^3 :=
  (mul_le_mul_of_nonneg_right (by norm_num : (262144:ℝ) ≤ 1073741824) (by positivity)).trans h.prec

theorem precision : 1024 * (Q:ℝ)^11 ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h.ht.pos.le
  refine le_trans ?_ h.prec
  rw [mul_pow, ←pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem qpow {r : ℕ} (hr : r ≤ 11) : (Q:ℝ)^r ≤ t :=
  (pow_le_pow_right₀ h.q1 hr).trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 1024)).trans h.precision)

theorem nodes : 52428800*(Q:ℝ)^66 ≤ t^6 := by
  rw [show (6:ℕ) = 3*2 by decide, pow_mul t]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.prec 2)
  rw [mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num : (52428800:ℝ) ≤ 1073741824^2) (by positivity)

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

theorem mesh : t^2 * (2 * (Q:ℝ)^60) ≤ J^(1/20:ℝ) := by
  have ht := h.ht.pos
  have bound : (2 * (Q:ℝ)^60)^20 ≤ t^109 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 109)
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 60*20 = 1+11*109 by decide,
      pow_add _ 1,pow_one,←mul_assoc]
    have up : (Q:ℝ) ≤ 2^960 := by exact_mod_cast h.upper
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    refine (mul_le_mul_of_nonneg_left up (by norm_num : 0 ≤ (2:ℝ)^20)).trans ?_
    rw [←pow_add, show (1024:ℝ) = 2^10 by norm_num, ←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le, show (1/20:ℝ)*(20:ℕ) = 1 by norm_num,
    Real.rpow_one, mul_pow]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  rw [←pow_mul, ←pow_add]
  exact h.ht.height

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

theorem rpow20 {r k : ℕ} (hr : r*20 ≤ 149*k) :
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
theorem tall : 2*t^67 ≤ J^(9/20:ℝ) := by
  have ht := h.ht.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (9/20:ℝ)*(20:ℕ) = (↑(9:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow, ←pow_mul]
  have h2 : (2:ℝ)^20 ≤ t := (by norm_num : (2:ℝ)^20 ≤ 10^100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 9)
  rw [← pow_succ', ←pow_mul]

theorem capacity : (Q:ℝ)^60 * t^65 ≤ J^(19/40:ℝ) := by
  have ht := h.ht.pos
  have bound : ((Q:ℝ)^60)^2 ≤ t^11 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.qpow le_rfl) 11)
    rw [←pow_mul, ←pow_mul]
    exact pow_le_pow_right₀ h.q1 (by decide)
  apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (19/40:ℝ)*(40:ℕ) = (↑(19:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, show ((Q:ℝ)^60)^40 = (((Q:ℝ)^60)^2)^20 by rw [←pow_mul _ 2 20]]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound 20) (by positivity)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 19)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

theorem pow_root {r : ℕ} (hr : r ≤ 7) : t^r ≤ J^(1/20:ℝ) :=
  (pow_le_pow_right₀ h.ht.one hr).trans h.root

theorem lam_rpow : (S.lam:ℝ) ≤ J^(7/20:ℝ) :=
  h.lam_upper.trans h.rank

theorem lam2 : (S.lam:ℝ)^2*(1000*t^2) ≤ J^(14/20:ℝ) := by
  have ht := h.ht.pos
  have hl : (S.lam:ℝ) ≤ 2 * t^51 := by
    rw [h.num.lam]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ t^51 by positivity),one_le_pow₀ (n:=51) h.ht.one]
  refine le_trans (show (S.lam:ℝ)^2*(1000*t^2) ≤ 4000 * t^104 by
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.lam.2) hl 2) (by positivity)) ?_
    exact le_of_eq (by ring)) ?_
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.ht.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.ht.Jpos.le,
      show (14/20:ℝ)*(20:ℕ) = (↑(14:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow, ←pow_mul]
  have h4 : (4000:ℝ)^20 ≤ t := (by norm_num : (4000:ℝ)^20 ≤ 10^100).trans h.ht.huge
  refine le_trans (mul_le_mul_of_nonneg_right h4 (by positivity)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.ht.height 14)
  rw [← pow_succ', ←pow_mul]
  exact pow_le_pow_right₀ h.ht.one (by decide)

end Parameters

end ErdosWoods.Three.Levels
