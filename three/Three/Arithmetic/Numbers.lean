import Three.Residue.Sizes
import Three.Rule.Apply

/-!
# The endpoint of the three-term estimate

Check the numerical conditions used in §§9–11 of justin, 2612.05329v1.
The equality 3 · 31403743 = 1141 · (9 + 86 · 960) is exact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.Arithmetic
open Real
variable {J t : ℝ}


theorem window_bound (ht : 0 < t) (hl : 18000 ≤ log t)
    {Z : ℝ} (hz : 0 ≤ Z) (hp : Z ≤ 2400000 * log t) :
    2 * 10 ^ 144 * Z ^ 72 ≤ t := by
  let x := log t / 1000
  have hx : 18 ≤ x := by dsimp [x]; linarith
  have px : 0 ≤ x := by linarith
  have ex : x ≤ exp x := by linarith only [add_one_le_exp x]
  have ht' : exp x ^ 1000 = t := by
    rw [← exp_nat_mul, show (↑(1000 : ℕ) : ℝ) * x = log t by dsimp [x]; ring, exp_log ht]
  have a : 2 * (10:ℝ)^144 * 2400000000^72 ≤ x^928 :=
    le_trans (by exact_mod_cast (show 2 * (10:ℕ)^144 * 2400000000^72 ≤ 18^928 by decide +kernel))
      (pow_le_pow_left₀ (by norm_num) hx 928)
  have b : Z ≤ 2400000000*x := by dsimp [x]; linarith
  calc
    _ ≤ 2 * 10 ^ 144 * (2400000000*x)^72 := by gcongr
    _ = (2 * 10 ^ 144 * 2400000000^72) * x^72 := by simp only [mul_pow,mul_assoc]
    _ ≤ x^928 * x^72 := by gcongr
    _ = x^1000 := (pow_add x 928 72).symm
    _ ≤ exp x ^ 1000 := by gcongr
    _ = t := ht'

theorem larger_sizes (ht : 0 < t) (hl : 18000 ≤ log t) (lo : t^1141 ≤ J) (hi : J ≤ t^1198860) :
    Residue.Sizes J t := by
  have j := log_le_log (lt_of_lt_of_le (by positivity) lo) hi
  have l := log_le_log (by positivity) lo
  rw [log_pow,Nat.cast_ofNat] at j l
  have a : 2 * log J + 4 ≤ 2400000 * log t := by linarith
  have b : 1 ≤ 2 * log J + 4 := by linarith
  have p : 0 ≤ 2 * log J + 4 := by linarith
  have c := window_bound ht hl p a
  refine ⟨ht,hl,lo,c,le_sqrt_of_sq_le (le_trans ?_ c)⟩
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ b (by decide)) (by positivity) (by positivity)

theorem sizes (ht : 0 < t) (hl : 18000 ≤ log t) (lo : t^1141 ≤ J) (hi : J ≤ t^2200) :
    Residue.Sizes J t :=
  larger_sizes ht hl lo (hi.trans (pow_le_pow_right₀
    (by rw [← log_nonneg_iff ht]; linarith) (by decide)))

theorem precision {Q : ℕ} (hq : Q ≤ 2^960) (ht : 0 < t) (hj : t^1141 = J)
    (hi : Threshold.cutoff ≤ J) : 512 * (Q:ℝ)^86 ≤ t^3 := by
  have q : (Q:ℝ) ≤ 2^960 := by exact_mod_cast hq
  apply le_trans (b:=512*((2:ℝ)^960)^86) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg Q) q 86) (by norm_num))
  rw [show (512:ℝ) = 2^9 by norm_num, ← pow_mul, ← pow_add]
  apply le_of_pow_le_pow_left₀ (by decide : (1141 : ℕ) ≠ 0) (by positivity)
  rw [← pow_mul, ← pow_mul, mul_comm 3 1141, pow_mul t, hj]
  change (2:ℝ)^(31403743*3) ≤ J^3
  rw [pow_mul]
  exact pow_le_pow_left₀ (show 0 ≤ Threshold.cutoff by unfold Threshold.cutoff; positivity) hi 3

theorem at_cutoff (hi : Threshold.cutoff ≤ J) :
    ∃ t, t^1141 = J ∧ Residue.Sizes J t ∧ 512*(Rule.R:ℝ)^86 ≤ t^3 := by
  have lp := log_le_log (by unfold Threshold.cutoff; positivity) hi
  rw [Threshold.cutoff, log_pow,Nat.cast_ofNat] at lp
  let t := exp (log J / 1141)
  have ht : 0 < t := exp_pos _
  have pj : 0 < J := lt_of_lt_of_le (by unfold Threshold.cutoff; positivity) hi
  have hj : t^1141 = J := by
    dsimp [t]
    rw [← exp_nat_mul, Nat.cast_ofNat, show (1141:ℝ) * (log J / 1141) = log J by ring,exp_log pj]
  have hl : 18000 ≤ log t := by
    dsimp [t]
    rw [log_exp]
    linarith only [lp, log_two_gt_d9]
  exact ⟨t,hj,sizes ht hl hj.le (hj.symm.le.trans (pow_le_pow_right₀
    (by rw [← log_nonneg_iff ht];linarith) (by decide))),precision le_rfl ht hj hi⟩

#print axioms at_cutoff
end ErdosWoods.Three.Arithmetic
