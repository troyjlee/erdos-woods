import SelectedTraceRow

/-!
# Sign of the mixed increment of a disjoint logarithmic row

Above the larger cutoff the derivative in the column variable is
2/(x²−m²). It is nonnegative and increases in the row index m.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real Set

def cross (m x : ℝ) := (log (x-m) - log (x+m))/m

theorem side_high {m n : ℕ} (h : m < n) :
    side m n = log (n-m:ℕ) - log (m+n:ℕ) := by
  simp only [side,displaced,not_le.mpr h,ne_of_gt h,Nat.sub_eq_zero_of_le h.le,
    Nat.cast_zero,log_zero,↓reduceIte]
  ring

theorem side_cross {m n : ℕ} (h : m < n) :
    side m n / m = cross m n := by
  rw [side_high h,cross,Nat.cast_sub h.le,Nat.cast_add,add_comm]

theorem side_nonpos {m n : ℕ} (h : m < n) : side m n ≤ 0 := by
  rw [side_high h]
  exact sub_nonpos.mpr (log_le_log
    (by exact_mod_cast Nat.sub_pos_of_lt h : 0 < ((n-m:ℕ):ℝ))
    (by exact_mod_cast (by omega : n-m ≤ m+n)))

theorem derivative_cross {m x : ℝ} (hm : 0 < m) (h : m < x) :
    HasDerivAt (cross m) (2/(x^2-m^2)) x := by
  have hp := sub_pos.mpr h
  have hx := hm.trans h
  have hy := show 0 < x^2-m^2 by nlinarith
  have d := ((((hasDerivAt_id' x).sub_const m).log hp.ne').sub
    (((hasDerivAt_id' x).add_const m).log (add_pos hx hm).ne')).div_const m
  convert d using 1
  · rfl
  field_simp
  ring

theorem rises {x y : ℝ} (f g : ℝ → ℝ) (h : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc x y, 0 ≤ g t) : f x ≤ f y :=
  (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg t (interior_subset ht))) (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def increment (m n : ℕ) := side m (n+1)/m - side m n / m

theorem increment_ge {m n : ℕ} (hm : 1 ≤ m) (h : m < n) :
    0 ≤ increment m n := by
  have hp : 0 < (m:ℝ) := by positivity
  have hn : (m:ℝ) < n := by exact_mod_cast h
  rw [increment,side_cross (by omega : m < n+1),side_cross h]
  apply sub_nonneg.mpr
  refine rises _ (fun t => 2/(t^2-(m:ℝ)^2)) (by exact_mod_cast Nat.le_succ n)
    (fun _ ht => derivative_cross hp (hn.trans_le ht.1)) ?_
  exact fun t ht => div_nonneg (by norm_num) (by nlinarith [hn.trans_le ht.1])

theorem increment_mono {i j n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (h : j < n) :
    increment i n ≤ increment j n := by
  have ha : 0 < (i:ℝ) := by positivity
  have hb : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hc : (j:ℝ) < n := by exact_mod_cast h
  have hh : cross j n - cross i n ≤ cross j (n+1:ℕ) - cross i (n+1:ℕ) := by
    refine rises (fun t => cross j t - cross i t)
      (fun t => 2/(t^2-(j:ℝ)^2) - 2/(t^2-(i:ℝ)^2))
      (by exact_mod_cast Nat.le_succ n)
      (fun t ht => (derivative_cross (ha.trans_le hb) (hc.trans_le ht.1)).sub
        (derivative_cross ha (hb.trans_lt (hc.trans_le ht.1)))) ?_
    intro t ht
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith [hc.trans_le ht.1])
      (by nlinarith)
  rw [increment,increment,side_cross (by omega : i < n+1),side_cross (hij.trans_lt h),
    side_cross (by omega : j < n+1),side_cross h]
  linarith

end ErdosWoods.Comparison.Orders.Trace
