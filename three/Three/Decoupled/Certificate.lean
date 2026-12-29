import Three.Decoupled.Numbers

/-!
# A lower limit for the present numerical certificate

The fine query forces t above the preceding dyadic sample, even when t
may vary continuously. Its 99th power then rules out exponent 215454
with the current height allowance. This only concerns these two
inequalities at the fixed value of eps_dec.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 20000
noncomputable section
namespace ErdosWoods.Three.Decoupled

private theorem preceding_sample {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (fine : (3675 / 1000 * (L * (708 / 100 / t ^ 3)) /
      (6780 / 10000 * L * eps_dec)) ^ 2 ≤ eps_dec / 3) :
    21558051 * (2:ℝ)^2150 < t := by
  have he := eps_dec_pos
  have eq : 3675 / 1000 * (L * (708 / 100 / t ^ 3)) / (6780 / 10000 * L * eps_dec) =
      260190 / (6780 * t ^ 3 * eps_dec) := by
    field_simp
    ring
  rw [eq, div_pow, div_le_div_iff₀ (by positivity) (by norm_num)] at fine
  have lo : (260190:ℝ)^2 * 3 ≤ 6780^2 * t^6 * eps_dec^3 := by
    refine fine.trans_eq ?_
    ring
  by_contra! h
  have bound := lo.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 6) (by norm_num))
    (pow_nonneg he.le 3))
  refine (not_lt_of_ge bound) ?_
  unfold eps_dec
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  exact_mod_cast (show 6780^2 * (21558051 * (2:ℕ)^2150)^6 *
      243680635133333379457647964395377541757526136077262938112^3 <
      260190^2 * 3 * (2^4532)^3 by decide +kernel)

/-- Lower bound on the exponent for every real choice of t satisfying
the current fine-query and height inequalities. We even allow the
height multiplier to increase from 680/1000 to 4/3. -/
theorem certificate_floor {L t : ℝ} {E : ℕ} (hL : 0 < L) (ht : 0 < t)
    (fine : (3675 / 1000 * (L * (708 / 100 / t ^ 3)) /
      (6780 / 10000 * L * eps_dec)) ^ 2 ≤ eps_dec / 3)
    (height : t^99 * (4 * 10^30 * 300000^5) ≤ 4/3 * (2:ℝ)^E) :
    215455 ≤ E := by
  by_contra! h
  have mantissa : (4:ℝ)/3 * 2^2604 < 21558051^99 * (4 * 10^30 * 300000^5) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast (show 4 * (2:ℕ)^2604 < 21558051^99 * (4 * 10^30 * 300000^5) * 3
      by decide +kernel)
  apply (not_lt_of_ge height)
  calc
    _ ≤ (4:ℝ)/3 * 2^215454 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega : E ≤ 215454)) (by norm_num)
    _ < (21558051 * (2:ℝ)^2150)^99 * (4 * 10^30 * 300000^5) := by
      rw [mul_pow, ← pow_mul, mul_right_comm,
        show (215454:ℕ) = 2604 + 2150 * 99 by decide, pow_add, ← mul_assoc]
      exact mul_lt_mul_of_pos_right mantissa (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (preceding_sample hL ht fine).le 99) (by positivity)

#print axioms certificate_floor
end ErdosWoods.Three.Decoupled
