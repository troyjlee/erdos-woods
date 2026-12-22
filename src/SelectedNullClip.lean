import SelectedNullDrift

/-!
# The reverse frequency cutoff

Use the lesser of z and N/m at dilation m. The constant part has only
finitely many corners, all of them division points of the endpoint N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open scoped ArithmeticFunction.vonMangoldt

def clip (N m : ℕ) (z : ℝ) := min z ((N:ℝ)/m)
def edges (N : ℕ) := (range N).image fun j => (N:ℝ)/↑(j+1:ℕ)
def offsetMean (k : Mode) (N : ℕ) (z : ℝ) :=
  rows N fun m => -(Λ m * k.char m / m) / clip N m z

variable {N m n : ℕ} {z : ℝ} (k : Mode)

theorem clip_const {u v c : ℝ} (hu : 0 < u) (h : u ≠ v) :
    HasDerivAt (fun z => -c/min z v) ((if u ≤ v then c else 0)/u^2) u := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_left h.le]
    have hd : HasDerivAt (fun z : ℝ => -c/z) (c/u^2) u := by
      convert (hasDerivAt_const u (-c)).div (hasDerivAt_id' u) hu.ne' using 1
      ring
    exact hd.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun z hz =>
      by simp only [min_eq_left (le_of_lt hz)])
  rw [ite_eq_right h.not_ge,zero_div]
  exact (hasDerivAt_const u (-c/v)).congr_of_eventuallyEq ((lt_mem_nhds h).mono
    fun z hz => by simp only [min_eq_right (le_of_lt hz)])

theorem clip_pos (hN : 0 < N) (hm : 0 < m) (hz : 0 < z) : 0 < clip N m z :=
  lt_min hz (by positivity)

theorem offsetMean_cont (hN : 0 < N) : ContinuousOn (offsetMean k N) (Set.Ioi 0) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  unfold offsetMean rows
  have h (j : ℕ) : ContinuousAt
      (fun u : ℝ => -(Λ (j+1)*k.char (j+1) / ↑(j+1:ℕ)) / clip N (j+1) u) z :=
    continuousAt_const.div (continuousAt_id.min continuousAt_const)
      (clip_pos hN (Nat.succ_pos _) hz).ne'
  exact tendsto_finsetSum _ (fun j _ => (h j).tendsto)

theorem offsetMean_deriv (hN : 0 < N) (hz : 1 ≤ z) (he : z ∉ edges N) :
    HasDerivAt (offsetMean k N) (primeMean k ⌊(N:ℝ)/z⌋₊/z^2) z := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hq : ⌊(N:ℝ)/z⌋₊ ≤ N := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) hz)
  have hh (j : ℕ) (hj : j ∈ range N) : z ≠ (N:ℝ)/↑(j+1:ℕ) := fun h =>
    he (mem_image.mpr ⟨j,hj,h.symm⟩)
  have hl (j : ℕ) : j+1 ≤ ⌊(N:ℝ)/z⌋₊ ↔ z ≤ (N:ℝ)/↑(j+1:ℕ) := by
    rw [Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)/z),le_div_iff₀ hp,
      le_div_iff₀ (by positivity),mul_comm]
  rw [primeMean]
  rw [← min_eq_right hq]
  rw [← rows_cut,rows,Finset.sum_div]
  refine HasDerivAt.fun_sum (u:=range N) (A':=fun j => (if j+1 ≤ ⌊(N:ℝ)/z⌋₊ then Λ (j+1)*k.char (j+1)/↑(j+1:ℕ) else 0)/z^2) (A:=fun j z => -(Λ (j+1)*k.char (j+1) / ↑(j+1:ℕ)) / clip N (j+1) z) ?_
  intro j hj
  simp only [hl]
  exact clip_const hp (hh _ hj)

end ErdosWoods.Comparison.Orders.Null
