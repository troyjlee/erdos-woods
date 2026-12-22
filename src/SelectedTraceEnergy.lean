import SelectedTraceKernel
import SelectedTraceTail

/-!
# Scalar trace profiles of arbitrarily small energy

Truncate the periodic carry at the end of a full period. The completed
row calculation and the finite corner estimate give convergence to zero
of the actual quadratic form, with its exact prime-power contact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

theorem side_balance (H N : ℕ) :
    (rows (H*N) fun m => rows (H*N) fun n =>
      jump H m * jump H n * (side m n / m)) =
    rows (H*N) (fun m => jump H m * row H m (H*N) / m) := by
  apply rows_congr
  intro m _ _
  rw [row,← rows_mul]
  simp only [rows,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem other_balance (H N : ℕ) :
    (rows (H*N) fun m => rows (H*N) fun n =>
      jump H m * jump H n * (side n m / n)) =
    rows (H*N) (fun m => jump H m * row H m (H*N) / m) := by
  rw [rows_swap,← side_balance]
  exact rows_congr fun _ _ _ => rows_congr fun _ _ _ => by ring

theorem arch_balance (H N : ℕ) :
    2 * arch H N = rows (H*N) (fun m => jump H m * row H m (H*N) / m) -
      G * squares H N := by
  let M := H*N
  have h : 4 * arch H N =
      -2 * G * squares H N +
        (rows M fun m => rows M fun n => jump H m * jump H n * (side m n / m)) +
        (rows M fun m => rows M fun n => jump H m * jump H n * (side n m / n)) := by
    rw [arch,← jump_rect,← jump_min,← rows_mul,← rows_mul,← rows_add,← rows_add]
    refine rows_congr fun m hm _ => ?_
    rw [← rows_mul,← rows_mul,← rows_add,← rows_add]
    refine rows_congr fun n hn _ => ?_
    linear_combination (jump H m * jump H n) * (kernel_split hm hn)
  unfold M at h
  rw [side_balance,other_balance] at h
  linarith

def energy (H N : ℕ) := arch H N + length H N * mass H N - contact H N

variable (H : ℕ) [NeZero H]

theorem energy_split (N : ℕ) :
    2 * energy H N = restored H N +
      rows (H*N) (fun m => jump H m * tailValue H N m) := by
  have he : rows (H*N) (fun m => jump H m * row H m (H*N) / m) =
      rows (H*N) (fun m => jump H m * rowValue H m / m) +
      rows (H*N) (fun m => jump H m * tailValue H N m) := by
    rw [← rows_add]
    exact rows_congr fun _ _ _ => by unfold tailValue; ring
  unfold energy restored
  linarith only [arch_balance H N,he]

theorem corner_limit :
    Tendsto (fun n : ℕ => log (2*n+1:ℕ)/(n:ℝ)) atTop (𝓝 0) := by
  have h := log_over.add (const_over (log 3))
  rw [add_zero] at h
  refine limit_zero h ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)),← add_div,
    ← log_mul (by positivity) (by norm_num : (3:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right
    (log_le_log (by positivity) (by push_cast; linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]))
    (Nat.cast_nonneg _)

theorem corner_vanish :
    Tendsto (fun N => rows (H*N) (fun m => jump H m * tailValue H N m)) atTop (𝓝 0) := by
  have h := (((corner_limit.comp (cycles H)).const_mul (H:ℝ)).const_mul (H:ℝ))
  rw [mul_zero,mul_zero] at h
  exact limit_zero h ((eventually_ge_atTop 1).mono fun _ hn => tail_bound H hn)

theorem energy_limit : Tendsto (energy H) atTop (𝓝 0) := by
  have h := ((restored_limit H).add (corner_vanish H)).div_const (2:ℝ)
  rw [add_zero,zero_div] at h
  refine h.congr' (.of_forall fun n => ?_)
  rw [← energy_split,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem small_energy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, |energy H N| < ε := by
  simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp (energy_limit H) ε he)

#print axioms energy_limit
end ErdosWoods.Comparison.Orders.Trace
