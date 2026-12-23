import Three.Rule.Length

/-!
# Room for all denominator and height losses

We use a tangent bound for the logarithm at 2^810080. This avoids
a monotonicity calculation involving a tower of exponentials.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


def R : ℕ := 2^960
/-- A common upper bound on both the paper's charge R¹² and the
larger charge in the existing general theorem. -/
def charge : ℕ := 2^810000
def pivot : ℕ := 2^810080

theorem charge_pos : 0 < (charge:ℝ) := by
  exact_mod_cast (show 0 < charge by decide +kernel)

theorem charge_one : 1 ≤ (charge:ℝ) := by
  exact_mod_cast (show 1 ≤ charge by decide +kernel)

theorem pivot_large : (1000000000000000:ℝ)*charge ≤ pivot := by
  exact_mod_cast (show 1000000000000000*charge ≤ pivot by decide +kernel)

theorem threshold_room (h : cutoff ≤ H) : 1000000*(pivot:ℝ) ≤ H := by
  calc
    _ ≤ (2:ℝ)^810100 := by
      exact_mod_cast (show 1000000*pivot ≤ 2^810100 by decide +kernel)
    _ ≤ cutoff := pow_le_pow_right₀ (by norm_num) (by decide : 810100 ≤ 31403743)
    _ ≤ H := h

theorem pivot_log : log (pivot:ℝ) ≤ 810080 := by
  rw [pivot,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem scaled_log (h : cutoff ≤ H) : pivot * log (7*H) ≤ 8*H := by
  have pos : (0:ℝ) < pivot := lt_of_lt_of_le (mul_pos (by norm_num) charge_pos) pivot_large
  have hh := threshold_room h
  have hp : 0 < H := by linarith only [pos,hh]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (7*H)/(pivot:ℝ))
  rw [log_div (by positivity) pos.ne'] at ht
  have bound := mul_le_mul_of_nonneg_left ht pos.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ pos.ne'] at bound
  linarith only [bound,hh,pos,mul_le_mul_of_nonneg_left pivot_log pos.le]

theorem log_q (h : cutoff ≤ H) (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*H)^10) :
    1000000000000 * (charge:ℝ) * log q ≤ H := by
  have hh := threshold_room h
  have hp : 0 < (pivot:ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) charge_pos) pivot_large
  have hH : 0 < H := by linarith only [hp,hh]
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have t := log_le_log (by positivity) qt
  rw [log_mul (by norm_num) (by positivity),log_pow] at t
  push_cast at t
  have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have u : log q ≤ 1+10*log (7*H) := by linarith only [t,r]
  have b := mul_le_mul_of_nonneg_left u hp.le
  have c := mul_le_mul_of_nonneg_right pivot_large (log_pos hq').le
  linarith only [scaled_log h,hh,b,c,hH]

theorem loss (h : cutoff ≤ H) (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*H)^10) :
    330 * log q ≤ H/1000000000 := by
  have hl := log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  linarith only [hl,log_q h hq qt,mul_le_mul_of_nonneg_right charge_one hl.le]

theorem grid_room (h : cutoff ≤ H) : 100000 * (charge:ℝ) ≤ H := by
  linarith only [charge_pos,pivot_large,threshold_room h]

#print axioms log_q
end ErdosWoods.Three.Rule
