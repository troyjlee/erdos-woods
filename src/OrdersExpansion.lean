import OrdersDirections

/-!
# Accumulation of widening along an arbitrary path of gates

The required leaf interval is the nominal dyadic interval with a multiplicative
factor (1−η)^d on its left and (1+η)^d on its right. The printed marking
convention of an additive enlargement ε in log-frequency is enough whenever
2 d η ≤ ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open OAI.NumberTheory.Beal Cone
open scoped Classical

variable {η : ℝ}

open Real hiding Angle

def pad (I : Band) (ε : ℝ) (he : 0 ≤ ε) : Band where
  lo := exp (-ε) * I.lo
  hi := exp ε * I.hi
  pos := mul_pos (exp_pos _) I.pos
  lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (exp_le_exp.mpr (by linarith)) I.lt I.pos.le (exp_pos _)

theorem pad_len (I : Band) (ε : ℝ) (he : 0 ≤ ε) : (pad I ε he).len = I.len + 2*ε := by
  rw [Band.len_eq, Band.len_eq]
  dsimp only [pad]
  rw [log_mul (exp_pos _).ne' I.pos.ne',log_mul (exp_pos _).ne' I.hi_pos.ne',
    log_exp, log_exp]
  ring

namespace Pitch
variable (h : Pitch η)

def path (I : Band) (d : ℕ) : Band where
  lo := ((1-η)/2)^d * I.lo
  hi := ((1+η)/2)^d * I.hi
  pos := mul_pos (pow_pos (by linarith [h.small]) _) I.pos
  lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (pow_le_pow_left₀ (by linarith [h.small]) (by linarith [h.pos]) _)
    I.lt I.pos.le (pow_pos (by linarith [h.pos]) _)

@[simp] theorem path_zero (I : Band) : h.path I 0 = I := by
  ext <;> simp [path]

theorem path_step (I : Band) (a : Angle) (ha : a.η = η) (d : ℕ) :
    h.path I (d+1) = h.path (a.leaf I) d := by
  ext <;> simp [path,ha,pow_succ,mul_assoc]

theorem path_sub (I : Band) (d : ℕ) {ε : ℝ} (he : 0 ≤ ε) (hle : 2*d*η ≤ ε) :
    h.path I d ≤ pad (I.scale ((1/2)^d) (by positivity)) ε he := by
  have lo : exp (-2*η) ≤ 1-η := by
    rw [show -2*η = -(2*η) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hb := add_one_le_exp (2*η)
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 1-η by linarith [h.small]),
      mul_le_mul_of_nonneg_left h.small h.pos.le,h.pos]
  have hi : 1+η ≤ exp (2*η) := by linarith [add_one_le_exp (2*η),h.pos]
  rw [Band.le_iff]
  constructor
  · have t : exp (-ε) ≤ (1-η)^d := by
      apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le lo d)
      rw [← exp_nat_mul,exp_le_exp]
      linarith
    dsimp [path,pad]
    rw [show (1-η)/2 = (1-η)*(1/2) by ring, mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (by positivity)) I.pos.le
  · have t : (1+η)^d ≤ exp ε := by
      apply le_trans (pow_le_pow_left₀ (by linarith [h.pos]) hi d)
      rw [← exp_nat_mul,exp_le_exp]
      linarith
    dsimp [path,pad]
    rw [show (1+η)/2 = (1+η)*(1/2) by ring, mul_pow,← mul_assoc (exp ε)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (by positivity)) I.hi_pos.le

end Pitch
#print axioms Pitch.path_sub
end ErdosWoods.Comparison.Orders.Tree
