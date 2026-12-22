import SelectedNullPacket
import SelectedNullMertens
import SelectedNullRemainder

/-!
# The constant modes of the reverse dilation

A moving cutoff gives a Mertens sum up to floor(N/z). Its difference
from the centering of the direct term tends to zero, uniformly inside
each fixed cell. It is bounded on all cells below the cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.vonMangoldt

variable (k : Mode)

def primeMean (k : Mode) (M : ℕ) :=
  rows M (fun m => Λ m * k.char m / m)

def defect (k : Mode) (y : ℝ) :=
  primeMean k ⌊y⌋₊ - k.pole * log y - k.drift 1

theorem Mode.pole_abs : |k.pole| ≤ 1 := by cases k <;> norm_num [Mode.pole]

theorem mean_limit : Tendsto (fun N => primeMean k N - k.pole*log N - k.drift 1)
    atTop (𝓝 0) := by
  cases k
  · simpa only [primeMean,Mode.char,mul_one,Mode.pole,one_mul,Mode.drift,log_one,zero_add,
      sub_self] using Null.principal.sub_const (-eulerMascheroniConstant)
  simpa only [primeMean,Mode.char,Mode.pole,zero_mul,sub_zero,Mode.drift,chi,sub_self]
    using twisted.sub_const (4*phi (1/4))

theorem defect_estimate {y : ℝ} (hy : 1 ≤ y) :
    |defect k y - (primeMean k ⌊y⌋₊ - k.pole*log ⌊y⌋₊ - k.drift 1)| ≤ 1/↑⌊y⌋₊ := by
  have hp : 0 < (⌊y⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hy
  rw [defect,show primeMean k ⌊y⌋₊ - k.pole*log y - k.drift 1 -
      (primeMean k ⌊y⌋₊ - k.pole*log ⌊y⌋₊ - k.drift 1) =
    - k.pole * (log y - log ⌊y⌋₊) by ring,abs_mul,abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) k.pole_abs).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hp (Nat.floor_le (by linarith)))),
    ← log_div (by linarith) hp.ne']
  refine (log_le_sub_one_of_pos (by positivity : 0 < y/↑⌊y⌋₊)).trans ?_
  field_simp
  linarith [Nat.lt_floor_add_one y]

theorem defect_limit : Tendsto (defect k) atTop (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => ⌊y⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hh := (mean_limit k).comp ht
  have h : Tendsto (fun y => defect k y -
      (primeMean k ⌊y⌋₊ - k.pole*log ⌊y⌋₊ - k.drift 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun y => norm_nonneg _) ((eventually_ge_atTop 1).mono
      fun y hy => by rw [Real.norm_eq_abs];exact defect_estimate k hy)
      ((const_over 1).comp ht)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h.add hh

theorem defect_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → |defect k y| ≤ C := by
  obtain ⟨C,hC⟩ := (mean_limit k).abs.bddAbove_range
  refine ⟨1+|C|,by positivity,fun y hy => ?_⟩
  have hh := (hC (Set.mem_range_self ⌊y⌋₊)).trans (le_abs_self C)
  have he := defect_estimate k hy
  have ht : 1/(⌊y⌋₊:ℝ) ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast Nat.floor_pos.mpr hy)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (he.trans ht))).trans (add_le_add_right hh _)

theorem defect_center {z : ℝ} {N : ℕ} (hz : 0 < z) (hN : 0 < N) :
    primeMean k ⌊(N:ℝ)/z⌋₊ = k.pole*log N + k.drift z + defect k (N/z) := by
  rw [defect,log_div (by positivity) hz.ne']
  cases k <;> simp only [Mode.pole,Mode.drift,log_one] <;> ring

end ErdosWoods.Comparison.Orders.Null
