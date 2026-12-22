import SelectedNullInversion

/-!
# Cancellation of the two odd Möbius transforms

A logarithmic weight turns a mean-zero Mangoldt estimate into a
mean-zero estimate for inverse coefficients. The loss from removing
that weight is at most the Stirling remainder on the linear scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

theorem Mean.sublinear {f : ℕ → ℝ} (h : Mean f 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |rows n f| ≤ C + ε*n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε hε)
  let C := ∑ n ∈ range (M+1), |rows n f|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun n => ?_⟩
  by_cases hn : n ≤ M
  · exact (single_le_sum (f:=fun n => |rows n f|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_right (by positivity))
  have h' := hM n (by omega)
  rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,div_lt_iff₀ (by exact_mod_cast
    (show 0 < n by omega): 0 < (n:ℝ))] at h'
  exact h'.le.trans (le_add_of_nonneg_left hc)

theorem nat_log : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Mean.convolution {f g : ℕ → ℝ} (h : Mean f 0) (hg : ∀ n, |g n| ≤ 1) :
    Tendsto (fun N : ℕ => rows N (conv g f)/N/log N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC,hb⟩ := h.sublinear (half_pos hε)
  have ht := ((harm_limit.const_mul (ε/2)).const_add C).div_atTop nat_log
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop (0:ℕ),
    nat_log.eventually (eventually_gt_atTop 0)] with N h1 hn hl
  have hm : |rows N (conv g f)| ≤ N*C + ε/2*N*harm N := by
    rw [rows_conv,harm,← rows_const,← rows_mul,← rows_add]
    refine (rows_abs _ _).trans (rows_le fun n _ _ => ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ((hb _).trans
      (add_le_add_right ?_ _))
    refine (mul_le_mul_of_nonneg_left Nat.cast_div_le (half_pos hε).le).trans ?_
    exact le_of_eq (by ring)
  rw [Real.dist_eq,sub_zero,abs_div,abs_div,Nat.abs_cast,abs_of_pos hl]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ))) hl.le)
  field_simp at h1 ⊢
  linarith

theorem Mean.remove_log {f : ℕ → ℝ} (hg : ∀ n, |f n| ≤ 1)
    (h : Tendsto (fun N : ℕ => rows N (fun n => f n*log n)/N/log N)
      atTop (𝓝 0)) : Mean f 0 := by
  have ht := (stirling_leading.neg.div_atTop nat_log)
  suffices H : Tendsto (fun N : ℕ => rows N f/N -
      rows N (fun n => f n*log n)/N/log N) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using! H.add h
  refine limit_zero ht ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),nat_log.eventually (eventually_gt_atTop 0)]
    with N hn hl
  have hm : |log N * rows N f - rows N (fun n => f n*log n)| ≤
      N * log N - fac N := by
    rw [← rows_mul,← rows_sub,← rows_const,← fac_rows,← rows_sub]
    refine (rows_abs _ _).trans (rows_le fun n h₁ h₂ => ?_)
    rw [show log N * f n - f n * log n = f n * (log N - log n) by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast h₂)))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (log_le_log (by positivity)
      (by exact_mod_cast h₂))) (hg n)
  rw [show rows N f/N - rows N (fun n => f n*log n)/N/log N =
      (log N*rows N f - rows N (fun n => f n*log n))/N/log N by field_simp,
    abs_div,abs_div,Nat.abs_cast,abs_of_pos hl]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm
    (Nat.cast_nonneg _)) hl.le).trans (le_of_eq ?_)
  field_simp
  ring

theorem invChi_mean (c : ℕ → ℝ) (hc : ∀ m n, c (m*n) = c m * c n) (h1 : c 1 = 1)
    (hb : ∀ n, |c n| ≤ 1) (t : ℝ) (h : Mean (fun m => (Λ m - t)*c m) 0) :
    Mean (invChi c) 0 := by
  refine Mean.remove_log (invChi_bound hb) ?_
  have H := (h.convolution (invChi_bound hb)).neg.sub ((const_over t).div_atTop nat_log)
  simp only [neg_zero,sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hh : rows N (fun n => if n=1 then t else 0) = t := by
    simp [rows,hn]
  have he : rows N (conv (invChi c) (fun m => (Λ m - t)*c m)) =
      -rows N (fun n => invChi c n * log n) - t := by
    rw [rows_congr (f:=conv (invChi c) (fun m => (Λ m - t)*c m)) (g:=fun n => -(invChi c n*log n) - if n=1 then t else 0) (fun n _ _ => mu_conv c hc h1 t n)]
    simp only [rows_sub,hh]
    simp only [rows,sum_neg_distrib]
  rw [he]
  ring

theorem odd_bdd (n : ℕ) : |oddChar n| ≤ 1 := by
  rw [oddChar_even];split <;> norm_num

theorem odd_inv_mean : Mean (invChi oddChar) 0 :=
  invChi_mean oddChar oddChar_mul (by simp [oddChar]) odd_bdd 2 pnt_odd

theorem signed_inv_mean : Mean (invChi chi) 0 :=
  invChi_mean chi chi_mul chi_one chi_abs 0 (by simpa only [sub_zero] using pnt_twisted)
end ErdosWoods.Comparison.Orders.Null
