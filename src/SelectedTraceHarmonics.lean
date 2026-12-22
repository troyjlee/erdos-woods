import SelectedTraceBalance

/-!
# Harmonic sums on a complete multiplicative interval

The (1/N) control in the first estimate allows multiplication by
a logarithm in the balance. The second estimate uses the same
telescoping upper bound with the largest logarithm on the interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

theorem cycles (H : ℕ) [NeZero H] : Tendsto (fun n : ℕ => H*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (NeZero.pos H)) tendsto_id

theorem log_ratio {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n+1:ℕ):ℝ) ≤ log (n+1:ℕ) - log n ∧
    log (n+1:ℕ) - log n ≤ 1 / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h := show 0 < ((n+1:ℕ):ℝ) / n by positivity
  rw [← log_div (by positivity) hp.ne']
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos h),
    (log_le_sub_one_of_pos h).trans ?_⟩ <;> push_cast <;> field_simp <;> linarith

theorem thick_eq {n : ℕ} (hn : 1 ≤ n) :
    thick n = 1 / ((n:ℝ)*(n+1:ℕ)) := by
  rw [thick]
  push_cast
  field_simp
  ring

theorem thick_pos {n : ℕ} (hn : 1 ≤ n) : 0 < thick n := by
  rw [thick_eq hn]
  positivity

theorem merge_errors {N M : ℕ} (_hn : 1 ≤ N) (hnm : N ≤ M) {f : ℕ → ℝ}
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i, N ≤ i → i < M → |f (i+1) - f i| ≤ C * thick i) :
    |f M - f N| ≤ C / N := by
  suffices h : |f M - f N| ≤ C * (1/(N:ℝ) - 1/(M:ℝ)) by
    exact h.trans (by rw [mul_sub,mul_one_div]; exact sub_le_self _ (by positivity))
  induction M,hnm using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hi := ih fun i h₁ h₂ => he i h₁ (by omega)
    refine (abs_sub_le (f (j+1)) (f j) (f N)).trans ?_
    exact (add_le_add (he j h (by omega)) hi).trans (by unfold thick; apply le_of_eq; ring)

theorem harm_error {N M : ℕ} (hn : 1 ≤ N) (hnm : N ≤ M) :
    |harm M - harm N - (log M - log N)| ≤ 1 / (N:ℝ) := by
  rw [show harm M - harm N - (log M - log N) =
      (harm M - log M) - (harm N - log N) by ring]
  refine merge_errors hn hnm (f:=fun i => harm i - log i) zero_le_one ?_
  intro i hi _
  rw [harm,rows_succ,harm,thick,abs_le]
  obtain ⟨a,b⟩ := log_ratio (hn.trans hi)
  constructor <;> linarith

theorem logHarm_error {N M : ℕ} (hn : 1 ≤ N) (hnm : N ≤ M) :
    |2*(logHarm M - logHarm N) - ((log M)^2 - (log N)^2)| ≤
      (2 * log M + 2) / N := by
  rw [show 2*(logHarm M - logHarm N) - ((log M)^2 - (log N)^2) =
      (2 * logHarm M - (log M)^2) - (2 * logHarm N - (log N)^2) by ring]
  refine merge_errors hn hnm (f:=fun i => 2 * logHarm i - (log i)^2)
    (by have := log_natCast_nonneg M; positivity) ?_
  intro i hi him
  rw [logHarm,rows_succ,logHarm]
  have hlo := hn.trans hi
  have hlog := log_le_log (show 0 < ((i+1:ℕ):ℝ) by positivity)
    (by exact_mod_cast him : ((i+1:ℕ):ℝ) ≤ M)
  obtain ⟨ha,hb⟩ := log_ratio hlo
  let d := log (i+1:ℕ) - log i
  have hd : 0 ≤ d := le_trans (by positivity) ha
  have hb' : d - 1/((i+1:ℕ):ℝ) ≤ thick i :=
    sub_le_sub hb le_rfl
  have h₂ : d^2 ≤ 2 * thick i := by
    refine (pow_le_pow_left₀ hd hb 2).trans ?_
    rw [thick_eq hlo]
    push_cast
    field_simp
    linarith [show 1 ≤ (i:ℝ) by exact_mod_cast hlo]
  have h₃ := mul_le_mul (log_natCast_nonneg (i+1)) (sub_nonneg.mpr ha) (by norm_num)
    (log_natCast_nonneg (i+1))
  have h₄ := mul_le_mul hlog hb' (sub_nonneg.mpr ha) (log_natCast_nonneg M)
  have ht := thick_pos hlo
  have ht' := mul_nonneg (log_natCast_nonneg M) ht.le
  rw [abs_le]
  unfold d at h₂ h₄
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  constructor <;> linarith [sq_nonneg (log (i+1:ℕ) - log i)]

end ErdosWoods.Comparison.Orders.Trace
