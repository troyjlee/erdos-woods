import SelectedNullFlux
import SelectedTraceLimit

/-!
# Shifted balanced logarithms at an arbitrary positive argument

Increasing the argument by one leaves the limiting paired logarithms
unchanged. The finite correction consists of the two endpoint logs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Trace.Pairs

def initialLogs (x : ℝ) := rows ⌊x⌋₊ (fun n => log (x-n))
def block (x : ℝ) (N : ℕ) :=
  (∑ n ∈ range N, (log |n+1-x| - log (n+x))) - gap x * log N - 2*initialLogs x
def value (x : ℝ) := kummer x + G*saw x

theorem block_base {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (N : ℕ) :
    block x N = lag x N := by
  have he : initialLogs x = 0 := by simp [initialLogs,Nat.floor_eq_zero.mpr hx.2]
  rw [block,he,mul_zero,sub_zero,lag]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [abs_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) i,hx.2] : 0 < (i:ℝ)+1-x)]

theorem prefix_add_one {x : ℝ} (hx : 0 ≤ x) :
    initialLogs (x+1) = log x + initialLogs x := by
  simp only [initialLogs,rows,Nat.floor_add_one hx,sum_range_succ']
  rw [add_comm]
  congr 1
  · norm_num
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

theorem block_shift {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    block (x+1) N = block x N - (log |N-x|-log N) - (log (N+x)-log N) := by
  have h₁ := sum_range_sub (fun i : ℕ => log |(i:ℝ)-x|) N
  have h₂ := sum_range_sub (fun i : ℕ => log ((i:ℝ)+x)) N
  simp only [sum_sub_distrib,Nat.cast_zero,Nat.cast_add_one,zero_sub,abs_neg,log_abs,
    zero_add] at h₁ h₂
  simp only [block,prefix_add_one hx,gap,show ∀ y : ℝ, y+1-(x+1) = y-x from fun y => by ring,
    show ∀ y : ℝ, y+(x+1) = y+1+x from fun y => by ring,sum_sub_distrib,log_abs]
  linear_combination -h₁ - h₂

theorem log_shift (x : ℝ) :
    Tendsto (fun N : ℕ => log (N+x) - log N) atTop (𝓝 0) := by
  have h := (const_over x).const_add 1
  rw [add_zero] at h
  have ht := h.log one_ne_zero
  rw [log_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (-x))] with N hn hx
  rw [← log_div (by linarith : (N:ℝ)+x ≠ 0) (by positivity),add_div,div_self (by positivity)]

theorem block_shifted {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) :
    Tendsto (block (x+m)) atTop (𝓝 (2*phi x + G*gap x)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact (lag_phi x hx).congr' (.of_forall fun N => (block_base hx N).symm)
  | succ m ih =>
    have h := (ih.sub (log_shift (-(x+m)))).sub (log_shift (x+m))
    simp only [sub_zero] at h
    refine h.congr' (.of_forall fun N => ?_)
    rw [Nat.cast_succ,← add_assoc x (m:ℝ),block_shift (add_nonneg hx.1.le (Nat.cast_nonneg m)),
      log_abs,sub_eq_add_neg (N:ℝ)]

theorem block_limit {x : ℝ} (hx : 0 ≤ x) (hp : 0 < Int.fract x) :
    Tendsto (block x) atTop (𝓝 (2*value x)) := by
  have h := block_shifted (x:=Int.fract x) ⟨hp,Int.fract_lt_one x⟩ ⌊x⌋₊
  rw [show Int.fract x + (⌊x⌋₊:ℝ) = x by
    rw [Int.fract,← Int.natCast_floor_eq_floor hx,Int.cast_natCast,sub_add_cancel]] at h
  convert h using 2
  rw [value,kummer,saw,gap];ring

end ErdosWoods.Comparison.Orders.Null
