import SelectedNullCharge

/-!
# Stability of the finite-grid energy after the support ends

Dilation by an integer does not move the top index upward. Enlarging
the grid by appending zeros therefore changes none of the four costs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



variable {M R : ℕ} {f : ℕ → ℝ}

theorem rows_extend (h : M ≤ R) (hz : ∀ n > M, f n = 0) : rows R f = rows M f := by
  rw [← sub_eq_zero,rows_tail h]
  exact (rows_congr (g:=fun _ => 0) fun n hn _ => hz _ (lt_add_of_pos_right _ hn)).trans
    (by simp [rows])

theorem pair_extend (h : M ≤ R) (hz : ∀ n > M, f n = 0) (g : ℕ → ℝ) (q : ℕ) :
    pair R f g q = pair M f g q :=
  rows_extend h fun n hn => by simp [hz n hn]

theorem energy_extend (k : Mode) (h : M ≤ R) (h0 : f 0 = 0) (hz : ∀ n > M, f n = 0) :
    energy k R f = energy k M f := by
  have he : arch k R f f = arch k M f f := by
    refine (rows_extend h ?_).trans (rows_congr fun n hn _ => ?_)
    · intro n hn
      simp [hz n hn,rows]
    exact rows_extend h fun m hm => by simp [hz _ hm]
  have hc : contact k R f f = contact k M f f := by
    simp only [contact,pair_extend h hz]
    refine rows_extend h fun d hd => ?_
    have hq : pair M f f d = 0 := by
      refine (rows_congr (g:=fun _ => 0) ?_).trans (by simp [rows])
      intro n _ hn
      simp [Nat.div_eq_of_lt (hn.trans_lt hd),h0]
    simp [hq]
  have hm : mass R f = mass M f := rows_extend h fun n hn => by simp [hz n hn]
  have hl : length R f = length M f := rows_extend h fun n hn => by simp [hz n hn]
  rw [energy,he,hc,hm,hl,pair_extend h hz]
  rfl

theorem pair_limit {k : Mode} {T : ℕ}
    (h0 : f 0 = 0) (hz : ∀ n ≥ M, f n = 0) (hM : M ≤ T) {g : ℕ → ℝ}
    (h : Cancels k g T) :
    Tendsto (fun i => energy k (T*i) (g+f)) atTop (𝓝 (energy k M f)) := by
  have hv (i : ℕ) : f (T*i) = 0 := by
    rcases eq_zero_or_pos i with rfl|hi
    · simpa using h0
    exact hz _ (hM.trans (Nat.le_mul_of_pos_right _ hi))
  let C := ∑ n ∈ range (M+1), |f n|
  have hc (_i n : ℕ) : |f n| ≤ C := by
    by_cases hn : n ≤ M
    · exact single_le_sum (f:=fun n => |f n|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hn))
    rw [hz _ (not_le.mp hn).le,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have ht := (h.insert (fun _ => f) (fun _ => h0) hv (C:=C) hc).add_const (energy k M f)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  rw [energy_extend k (hM.trans (Nat.le_mul_of_pos_right _ hi)) h0
    (fun n e => hz n e.le),sub_add_cancel]

end ErdosWoods.Comparison.Orders.Null
