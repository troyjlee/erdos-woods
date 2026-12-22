import SelectedTraceCross

/-!
# Two summations by parts at the trace cutoff

The first summation turns the omitted columns into nonnegative mixed
increments. Their monotonicity in the row allows a second summation by
parts, bounding the entire change by one corner logarithm.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

theorem rows_step (N : ℕ) (f : ℕ → ℝ) :
    rows N (fun n => f (n+1) - f n) = f (N+1) - f 1 :=
  sum_range_sub (fun i => f (i+1)) N

variable (H : ℕ) [NeZero H]

def tail (H N K m : ℕ) :=
  rows (H*K) (fun j => carry H j * increment m (H*N+j))

def tailValue (H : ℕ) [NeZero H] (N m : ℕ) :=
  (row H m (H*N) - rowValue H m) / m

omit [NeZero H] in
theorem tail_eq (N K m : ℕ) :
    tail H N K m = (row H m (H*N) - row H m (H*(K+N))) / m := by
  unfold row
  rw [add_comm K N,mul_add,rows_translate,← sub_sub,sub_self,zero_sub]
  have hj (j : ℕ) : jump H (H*N+j) = jump H j := by
    simp only [jump,Nat.dvd_add_right (dvd_mul_right _ _)]
  simp_rw [hj]
  rw [carry_abel,tail,rows,rows,neg_div,sum_div,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [increment,Nat.add_assoc]
  ring

theorem tail_limit (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun K => tail H N K m) atTop (𝓝 (tailValue H N m)) := by
  simp_rw [tail_eq]
  exact (((row_limit H hm).comp (tendsto_add_atTop_nat N)).const_sub _).div_const _

theorem tail_nonneg {N m : ℕ} (hm : 1 ≤ m) (h : m ≤ H*N) :
    0 ≤ tailValue H N m := by
  refine ge_of_tendsto (tail_limit H N hm) (.of_forall fun K => ?_)
  unfold tail rows
  exact sum_nonneg fun i _ =>
    mul_nonneg (carry_nonneg _ _) (increment_ge hm (by omega : m < H*N+(i+1)))

theorem tail_mono {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (h : j ≤ H*N) :
    tailValue H N i ≤ tailValue H N j := by
  refine le_of_tendsto_of_tendsto (tail_limit H N hi) (tail_limit H N (hi.trans hij))
    (.of_forall fun K => ?_)
  exact rows_le fun k hk _ => mul_le_mul_of_nonneg_left
    (increment_mono hi hij (by omega : j < H*N+k)) (carry_nonneg H k)

theorem tail_max {N : ℕ} (hp : 1 ≤ H*N) :
    tailValue H N (H*N) ≤ H * (log (2*(H*N)+1:ℕ)/(H*N:ℕ)) := by
  let M := H*N
  refine le_of_tendsto (tail_limit H N hp) (.of_forall fun K => ?_)
  have h : rows (H*K) (fun j => increment M (M+j)) =
      side M (M+(H*K+1))/M - side M (M+1)/M := by
    simpa only [increment,Nat.add_assoc] using
      (rows_step (H*K) (fun j => side M (M+j)/M))
  refine (rows_le (g:=fun k => (H:ℝ) * increment M (M+k)) (fun k hk _ =>
    mul_le_mul_of_nonneg_right (carry_lt H k).le (increment_ge hp (by unfold M;omega)))).trans ?_
  rw [rows_mul,h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg H)
  have he : side M (M+1) = -log (2*M+1:ℕ) := by
    rw [side_high (by omega : M < M+1),Nat.add_sub_cancel_left,Nat.cast_one,log_one,zero_sub,
      show M+(M+1) = 2*M+1 by omega]
  rw [he,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left
    (div_nonpos_of_nonpos_of_nonneg (side_nonpos (by omega)) (Nat.cast_nonneg _))

theorem weight_mono {N : ℕ} (hp : 1 ≤ H*N) (f : ℕ → ℝ) (h : 0 ≤ f 1)
    (hs : ∀ i, 1 ≤ i → i < H*N → f i ≤ f (i+1)) :
    |rows (H*N) (fun i => jump H i * f i)| ≤ H * f (H*N) := by
  let g := fun i => f (min i (H*N))
  have he : rows (H*N) (fun i => jump H i * f i) =
      rows (H*N) (fun i => carry H i * (g i - g (i+1))) := by
    rw [← carry_abel]
    exact rows_congr fun i _ hi => by simp [g,min_eq_left hi]
  rw [he]
  refine (rows_abs ..).trans ?_
  have hi (i : ℕ) (ha : 1 ≤ i) (hb : i ≤ H*N) : g i ≤ g (i+1) := by
    rcases hb.eq_or_lt with e|e
    · subst i
      simp [g]
    simpa only [g,min_eq_left hb,min_eq_left (show i+1 ≤ H*N from e)] using hs i ha e
  refine (rows_le (g:=fun i => (H:ℝ) * (g (i+1) - g i)) fun i ha hb => ?_).trans ?_
  · rw [abs_mul,abs_of_nonneg (carry_nonneg _ _),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hi i ha hb))]
    exact mul_le_mul_of_nonneg_right (carry_lt H i).le (sub_nonneg.mpr (hi i ha hb))
  rw [rows_mul,rows_step]
  exact mul_le_mul_of_nonneg_left (by simpa [g,min_eq_left hp] using sub_le_self (f (H*N)) h)
    (Nat.cast_nonneg _)

theorem tail_bound {N : ℕ} (hn : 1 ≤ N) :
    |rows (H*N) (fun m => jump H m * tailValue H N m)| ≤
    H * (H * (log (2*(H*N)+1:ℕ)/(H*N:ℕ))) := by
  have hp := hn.trans (Nat.le_mul_of_pos_left N (NeZero.pos H))
  exact (weight_mono H hp _ (tail_nonneg H le_rfl hp)
    (fun i hi h => tail_mono H hi (Nat.le_succ i) h)).trans
    (mul_le_mul_of_nonneg_left (tail_max H hp) (Nat.cast_nonneg _))

end ErdosWoods.Comparison.Orders.Trace
