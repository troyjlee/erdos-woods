import SelectedNullMean
import SelectedPrimeCounts

/-!
# The two prime-number inputs

Only ordinary PNT and the two reduced classes modulo four are used.
Both are supplied by the pinned Wiener–Ikehara proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open ArithmeticFunction

def chi (n : ℕ) : ℝ := if n%4=1 then 1 else if n%4=3 then -1 else 0

@[simp] theorem chi_zero : chi 0 = 0 := rfl
@[simp] theorem chi_one : chi 1 = 1 := rfl

theorem chi_abs (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi;split_ifs <;> norm_num

theorem chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  unfold chi
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0 < 4)
  have hn := Nat.mod_lt n (by decide : 0 < 4)
  generalize m%4 = a at *
  generalize n%4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num

theorem Mean.of_strict {f : ℕ → ℝ} {a : ℝ} (hf : f 0 = 0)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / n) atTop (𝓝 a)) : Mean f a := by
  have hs : Tendsto (fun n : ℕ => (↑(n+1:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have H := (const_over 1).const_add 1
    rw [add_zero] at H
    refine H.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    push_cast
    rw [add_div,div_self (by positivity)]
  have H := (h.comp (tendsto_add_atTop_nat 1)).mul hs
  rw [mul_one] at H
  refine H.congr' (.of_forall fun N => ?_)
  change ((∑ i ∈ range (N+1), f i) / ↑(N+1:ℕ)) * (↑(N+1:ℕ) / (N:ℝ)) = rows N f / N
  rw [sum_range_succ',hf,add_zero,rows,div_mul_div_cancel₀ (by positivity)]

theorem pnt : Mean Λ 1 := Mean.of_strict (by simp) WeakPNT

theorem pnt_zero : Mean (fun n => Λ n - 1) 0 := by
  have h := Tendsto.sub_const pnt 1
  rw [sub_self] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun N hn => ?_)
  dsimp only;rw [rows_sub,rows_const,mul_one,sub_div,div_self (by positivity)]

theorem pnt_twisted : Mean (fun n => Λ n * chi n) 0 := by
  have h := (WeakPNT_AP (q:=4) (a:=1) (by decide) (by decide) (by decide)).sub
    (WeakPNT_AP (q:=4) (a:=3) (by decide) (by decide) (by decide))
  rw [sub_self] at h
  refine Mean.of_strict (by simp) (h.congr' (.of_forall fun N => ?_))
  rw [← sub_div,cumsum,cumsum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold chi
  split_ifs <;> first | omega | ring

theorem pnt_abs : ∃ D : ℝ, 0 < D ∧
    (∀ N, rows N (fun n => |Λ n - 1|) ≤ D*N) ∧
    (∀ N, rows N (fun n => |Λ n * chi n|) ≤ D*N) := by
  obtain ⟨D,hD,h⟩ := pnt.bounded
  refine ⟨D+1,by positivity,fun N => ?_,fun N => ?_⟩
  · have hm := rows_le (N:=N) (f:=fun n => |Λ n - 1|) (g:=fun n => Λ n + 1)
      fun n _ _ => abs_le.mpr (by constructor <;> linarith [vonMangoldt_nonneg (n:=n)])
    rw [rows_add,rows_const] at hm
    linarith [h N]
  · refine (rows_le (g:=fun n => Λ n) ?_).trans
      ((h _).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
    intro n _ _
    rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (chi_abs n)
end ErdosWoods.Comparison.Orders.Null
