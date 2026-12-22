import SelectedTraceLimit

/-!
# Transfer of cancellation to kernels in the quotient N/n

A uniform mesh on each unit interval for N/n suffices. This allows
jumps at integers and arbitrary bounded behaviour at infinity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


def Mean (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun N : ℕ => rows N f / N) atTop (𝓝 a)

theorem rows_const (N : ℕ) (c : ℝ) : rows N (fun _ => c) = N*c := by
  simp [rows]

theorem rows_cut (N M : ℕ) (f : ℕ → ℝ) :
    rows N (fun n => if n ≤ M then f n else 0) = rows (min N M) f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [rows_succ,ih]
    split
    · next h => rw [min_eq_left h,min_eq_left (by omega : N ≤ M),rows_succ]
    · next h => rw [min_eq_right (by omega : M ≤ N+1),min_eq_right (by omega : M ≤ N),add_zero]

theorem Mean.bounded {f : ℕ → ℝ} {a : ℝ} (h : Mean f a) :
    ∃ D : ℝ, 0 < D ∧ ∀ N, rows N f ≤ D*N := by
  obtain ⟨D,hD⟩ := h.bddAbove_range
  refine ⟨max 1 D,by positivity,fun N => ?_⟩
  rcases eq_or_ne N 0 with rfl|hn
  · simp
  exact (div_le_iff₀ (by positivity : (0:ℝ) < N)).mp
    ((hD (Set.mem_range_self N)).trans (le_max_right _ _))

namespace Mean

variable {f : ℕ → ℝ} {K : ℕ}

private theorem cut (h : Mean f 0) (hK : 0 < K) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun N : ℕ => rows N (fun n => if j ≤ K*N/n then f n else 0) / N)
      atTop (𝓝 0) := by
  have hk : Tendsto (fun N : ℕ => min N (K*N/j)) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (a*j)] with N hn hm
    exact le_min hn ((Nat.le_div_iff_mul_le hj).mpr
      (hm.trans (Nat.le_mul_of_pos_left N hK)))
  refine limit_zero (show Tendsto (fun N : ℕ => |rows (min N (K*N/j)) f / ↑(min N (K*N/j))|)
      atTop (𝓝 0) by simpa using (h.comp hk).abs) ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with N hn
  have e : rows N (fun n => if j ≤ K*N/n then f n else 0) = rows (min N (K*N/j)) f := by
    rw [← rows_cut]
    refine rows_congr fun n h₁ _ => ?_
    simp only [Nat.le_div_iff_mul_le h₁,Nat.le_div_iff_mul_le hj,mul_comm n]
  simp only [e,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast hn)
    (by exact_mod_cast min_le_left _ _)

private theorem cell (h : Mean f 0) (hK : 0 < K) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun N : ℕ => rows N (fun n => if j = K*N/n then f n else 0) / N)
      atTop (𝓝 0) := by
  have ht := (cut h hK hj).sub (cut h hK (Nat.succ_pos j))
  rw [sub_zero] at ht
  refine ht.congr' (.of_forall fun N => ?_)
  rw [← sub_div,← rows_sub]
  congr 1
  refine rows_congr fun n _ _ => ?_
  split_ifs <;> first | omega | ring

private def step (K : ℕ) (a : ℕ → ℝ) (N n : ℕ) :=
  if K*N/n ≤ K*K then a (K*N/n) else 0

private theorem step_eq (hK : 0 < K) (a : ℕ → ℝ) (N : ℕ) :
    rows N (fun n => f n * step K a N n) =
    rows (K*K) (fun j => a j * rows N (fun n => if j = K*N/n then f n else 0)) := by
  simp only [← rows_mul]
  rw [rows_swap]
  refine rows_congr fun n hn hN => ?_
  have hq : 1 ≤ K*N/n := (Nat.le_div_iff_mul_le hn).mpr
    (by rw [one_mul];exact hN.trans (Nat.le_mul_of_pos_left N hK))
  rw [step,rows]
  simp only [mul_ite,mul_zero]
  simp_rw [show ∀ j : ℕ, j+1 = K*N/n ↔ j = K*N/n-1 from fun j => by omega]
  simp only [sum_ite_eq',mem_range,Nat.sub_add_cancel hq]
  split_ifs <;> first | omega | ring

private theorem step_limit (h : Mean f 0) (hK : 0 < K) (a : ℕ → ℝ) :
    Tendsto (fun N : ℕ => rows N (fun n => f n * step K a N n) / N)
      atTop (𝓝 0) := by
  simp only [step_eq hK]
  simp only [rows,Finset.sum_div,mul_div_assoc]
  have hi := tendsto_finsetSum (range (K*K)) fun i _ =>
    (cell h hK (Nat.succ_pos i)).const_mul (a (i+1))
  simpa only [rows,mul_zero,sum_const_zero,Finset.sum_div] using hi

private theorem err {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ N, rows N (fun n => |f n|) ≤ D*N) (g : ℕ → ℕ → ℝ)
    (hg : ∀ N n, 0 < n → n ≤ N → |g N n| ≤ C)
    (hK : 0 < K) (a : ℕ → ℝ)
    (ha : ∀ N n, 0 < n → n ≤ N → |g N n - a (K*N/n)| ≤ C/K)
    {N : ℕ} (hN : 0 < N) :
    |rows N (fun n => f n * g N n)/N - rows N (fun n => f n * step K a N n)/N| ≤
      2*C*D/K := by
  have hk : (0:ℝ) < K := by positivity
  rw [← sub_div,← rows_sub,abs_div,Nat.abs_cast]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
  refine (rows_abs _ _).trans ((rows_le (g:=fun n =>
    C/K * |f n| + C * (if n ≤ N/K then |f n| else 0)) ?_).trans ?_)
  · intro n hn hn'
    rw [← mul_sub,abs_mul,mul_comm,step]
    by_cases h : K*N/n ≤ K*K
    · rw [ite_eq_left h]
      exact (mul_le_mul_of_nonneg_right (ha _ _ hn hn') (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by split <;> positivity))
    have hnK : n ≤ N/K := by
      have hj := (Nat.le_div_iff_mul_le hn).mp (le_of_not_ge h)
      rw [mul_assoc] at hj
      exact (Nat.le_div_iff_mul_le hK).mpr ((Nat.mul_comm n _).le.trans
        (Nat.le_of_mul_le_mul_left hj hK))
    rw [ite_eq_right h,ite_eq_left hnK,sub_zero]
    exact (mul_le_mul_of_nonneg_right (hg _ _ hn hn') (abs_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [rows_add,rows_mul,rows_mul,rows_cut,min_eq_right (Nat.div_le_self N K)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb _) (by positivity : 0 ≤ C/K))
    (mul_le_mul_of_nonneg_left ((hb _).trans
      (mul_le_mul_of_nonneg_left Nat.cast_div_le hD)) hC)).trans ?_
  apply le_of_eq
  ring

theorem transfer (h : Mean f 0) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ N, rows N (fun n => |f n|) ≤ D*N) (g : ℕ → ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ N n, 0 < n → n ≤ N → |g N n| ≤ C)
    (ha : ∀ K : ℕ, 0 < K → ∃ a : ℕ → ℝ,
      ∀ N n, 0 < n → n ≤ N → |g N n - a (K*N/n)| ≤ C/K) :
    Tendsto (fun N : ℕ => rows N (fun n => f n * g N n)/N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((const_over (2*C*D)).eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨a,ha⟩ := ha K hK
  filter_upwards [eventually_gt_atTop (0:ℕ),
    Metric.tendsto_nhds.mp (step_limit h hK a) _ (half_pos hε)] with N hN hm
  simp only [Real.dist_eq,sub_zero] at hm ⊢
  have he := err hC hD hb g hg hK a ha hN
  linear_combination (abs_sub_abs_le_abs_sub (rows N (fun n => f n * g N n) / N)
    (rows N (fun n => f n * step K a N n) / N)) + he + hk + hm

end Mean
end ErdosWoods.Comparison.Orders.Null
