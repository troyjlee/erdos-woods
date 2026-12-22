import SelectedTraceResidues

/-!
# Vanishing of the residual term on complete periods
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real
variable {H : ℕ} [NeZero H]

/-- Positive indices through N, inclusive. -/
def rows (N : ℕ) (f : ℕ → ℝ) := ∑ n ∈ range N, f (n+1)

@[simp] theorem rows_zero (f : ℕ → ℝ) : rows 0 f = 0 := by simp [rows]
theorem rows_succ (N : ℕ) (f : ℕ → ℝ) : rows (N+1) f = rows N f + f (N+1) :=
  sum_range_succ _ _

theorem rows_congr {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ N → f n = g n) : rows N f = rows N g :=
  sum_congr rfl fun _ hn => h _ (Nat.succ_pos _) (mem_range.mp hn)

theorem rows_add (N : ℕ) (f g : ℕ → ℝ) :
    rows N (fun n => f n + g n) = rows N f + rows N g :=
  sum_add_distrib

theorem rows_sub (N : ℕ) (f g : ℕ → ℝ) :
    rows N (fun n => f n - g n) = rows N f - rows N g :=
  sum_sub_distrib _ _

theorem rows_mul (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    rows N (fun n => c * f n) = c * rows N f :=
  (mul_sum _ _ _).symm

theorem rows_shift (N : ℕ) (f : ℕ → ℝ) :
    rows N f + f 0 = (∑ n ∈ range N, f n) + f N :=
  (sum_range_succ' _ _).symm.trans (sum_range_succ _ _)

theorem range_period (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (H*N), f i) = ∑ r : ZMod H, ∑ j ∈ range N, f (H*j+r.val) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]
    congr 1
    symm
    refine sum_bij' (fun r _ => r.val) (fun i _ => (i:ZMod H))
      (fun r _ => mem_range.mpr r.val_lt) (fun _ _ => mem_univ _)
      (fun _ _ => ZMod.natCast_zmod_val _) ?_ (fun _ _ => rfl)
    intro i hi
    exact (ZMod.val_natCast H i).trans (Nat.mod_eq_of_lt (mem_range.mp hi))

theorem oddTerm_multiple (N : ℕ) : oddTerm H (H*N) = 0 := by simp [oddTerm]

theorem oddSum (N : ℕ) :
    2 * rows (H*N) (oddTerm H) = ∑ r : ZMod H, (strip r N + strip (-r) N) := by
  have he : rows (H*N) (oddTerm H) = ∑ r : ZMod H, strip r N := by
    have h := rows_shift (H*N) (oddTerm H)
    rw [oddTerm_multiple,show oddTerm H 0 = 0 by simp [oddTerm],add_zero,add_zero] at h
    exact h.trans (range_period N _)
  rw [he,two_mul,sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun i => by simp

theorem odd_limit (H : ℕ) [NeZero H] :
    Tendsto (fun N => rows (H*N) (oddTerm H)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (univ : Finset (ZMod H)) fun i _ => pair_limit i
  have e : ∑ i : ZMod H, residual i = 0 := by
    unfold residual
    rw [sum_sub_distrib,reflected,sub_self]
  rw [e] at h
  simp only [← Complex.ofReal_sum,← oddSum] at h
  have t : Tendsto (fun N => 2 * rows (H*N) (oddTerm H)) atTop (𝓝 0) :=
    tendsto_ofReal_iff.mp (by simpa only [Complex.ofReal_zero] using h)
  simpa only [zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    t.div_const (2:ℝ)

#print axioms odd_limit
end ErdosWoods.Comparison.Orders.Trace
