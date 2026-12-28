import Three.Residue.Sizes

/-!
# Cost at the lower endpoint of the arithmetic scale

For t^100 = 2^bits J, the quantity 2 log J + 4 grows by
200 log(t/T) as t moves away from T. A single exponential majorant
pays for both the 72nd power in the setup and the smaller terminal cost.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
noncomputable section
namespace ErdosWoods.Three.Arithmetic
open Real
variable {T J t : ℝ} {bits : ℕ}

/-- Transport a numerical inequality at T to all larger scales. -/
private theorem moveCost {k : ℕ} (hk : k ≤ 72) {c Z : ℝ} (hc : 0 ≤ c)
    (hT : 0 < T) (ht : T ≤ t) (hz : 0 ≤ Z)
    (hZ : Z ≤ 310000 + 200 * (log t - log T))
    (budget : c * 310000^k ≤ T) : c * Z^k ≤ t := by
  let u := (log t - log T) / 72
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (log_le_log hT ht)) (by norm_num)
  have h1 : 1 ≤ exp u := one_le_exp hu
  have h2 : Z ≤ 310000 * exp u := by
    have a := add_one_le_exp u
    have b : 72*u = log t - log T := by unfold u; ring
    linarith only [a,b,hZ,hu]
  calc
    _ ≤ c * (310000 * exp u)^k := by gcongr
    _ = c * 310000^k * (exp u)^k := by rw [mul_pow,mul_assoc]
    _ ≤ T * (exp u)^72 := mul_le_mul budget (pow_le_pow_right₀ h1 hk)
      (by positivity) hT.le
    _ = t := by
      rw [← exp_nat_mul,show (↑(72:ℕ) : ℝ) * u = log t - log T by
            push_cast; unfold u; ring,exp_sub,exp_log (hT.trans_le ht),exp_log hT]
      field_simp

theorem scaledHeight (hb : 700 ≤ bits)
    (lo : (2:ℝ)^2218 ≤ T) (hi : T ≤ (2:ℝ)^2240)
    (pay : (2:ℝ)^bits * (32 * 10^119 * 310000^36) ≤ T)
    (large : T^100 ≤ (2:ℝ)^bits * J) :
    ∃ t, Residue.Scaled J t ∧ T ≤ t := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) lo
  have hj : 0 < 2^bits * J := lt_of_lt_of_le (by positivity) large
  have jpos := pos_of_mul_pos_right hj (by positivity)
  let t := exp (log (2^bits * J) / 100)
  have ht : 0 < t := exp_pos _
  have eq : t^100 = 2^bits * J := by
    unfold t
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0), exp_log hj]
  have h : T ≤ t := le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) ht.le (large.trans_eq eq.symm)
  have hl : 1000 ≤ log t := by
    have u := log_le_log (by positivity) (lo.trans h)
    rw [log_pow] at u
    push_cast at u
    linarith only [u,log_two_gt_d9]
  have h1 : 1 ≤ t := by linarith only [hl,log_le_sub_one_of_pos ht]
  have bitsLe : (2:ℝ)^bits ≤ t :=
    (le_mul_of_one_le_right (by positivity) (by norm_num)).trans (pay.trans h)
  have htJ : t^99 ≤ J := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^bits)
    rw [←eq,pow_succ' t 99]
    exact mul_le_mul_of_nonneg_right bitsLe (by positivity)
  have j1 : 1 ≤ J := (one_le_pow₀ h1).trans htJ
  have hz : 1 ≤ 2 * log J + 4 := by linarith only [log_nonneg j1]
  have hZ : 2 * log J + 4 ≤ 310000 + 200 * (log t - log T) := by
    have top := log_le_log hT hi
    have a := congrArg log eq
    rw [log_pow,log_mul (by positivity) jpos.ne',log_pow] at a
    rw [log_pow] at top
    push_cast at a top
    have off := mul_le_mul_of_nonneg_right (show (700:ℝ) ≤ bits by exact_mod_cast hb)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [a,top,off,log_two_lt_d9]
  have setup : 2 * 10^144 * (2 * log J + 4)^72 ≤ t := by
    apply moveCost (by decide) (by norm_num) hT h (zero_le_one.trans hz) hZ
    exact le_trans (by exact_mod_cast (show 2 * 10^144 * 310000^72 ≤ (2:ℕ)^2218 by decide +kernel)) lo
  have c : (2:ℝ)^bits * (32 * 10^119 * (2 * log J + 4)^36) ≤ t := by
    rw [← mul_assoc]
    apply moveCost (by decide) (by positivity) hT h (zero_le_one.trans hz) hZ
    rwa [mul_assoc]
  have fee : t^99 * (32 * 10^119 * (2 * log J + 4)^36) ≤ J := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^bits)
    rw [mul_left_comm,←eq,pow_succ]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  refine ⟨t,⟨⟨ht,hl,htJ,setup,?_⟩,fee⟩,h⟩
  refine le_sqrt_of_sq_le (le_trans ?_ setup)
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hz (by decide)) (by positivity) (by positivity)

#print axioms scaledHeight
end ErdosWoods.Three.Arithmetic
