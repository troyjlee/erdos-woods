import SelectedSampling

/-!
# Refining rational samples on one multiplicative period

The same sequence works for the local reading and for the flag, while
allowing arbitrary additional cuts in every refinement.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset Real Filter
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith Selected NumberField

namespace Division

variable {B : Band} {C : Finset ℝ} (R : Division B C)
  (f g : ℝ → ℝ) (k : ℝ)

theorem estimate_congr (h : ∀ u ∈ B, f u = g u) : R.estimate f = R.estimate g := by
  refine sum_congr rfl fun I hI => ?_
  rw [h _ (R.under I hI (sample_mem I))]

theorem estimate_scale : R.estimate (fun u => k * f u) = k * R.estimate f := by
  rw [estimate,estimate,mul_sum]
  exact sum_congr rfl fun I _ => by ring

theorem estimate_add : R.estimate (fun u => f u + g u) = R.estimate f + R.estimate g := by
  simp only [estimate,mul_add,sum_add_distrib]

theorem estimate_sub : R.estimate (fun u => f u - g u) = R.estimate f - R.estimate g := by
  simp only [estimate,mul_sub,sum_sub_distrib]

end Division

def tol (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem tol_limit : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tol_squeeze {f : ℕ → ℝ} {a : ℝ} (h : ∀ n, |f n-a| ≤ tol n) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) h tol_limit

variable {E : Type} [Field E] [NumberField E] (s : Size) (j : Row) (q : Ratio)
  (v : FinPlace E) (extra : Finset ℝ)

def refining (n : ℕ) := plan s q v extra (tol n)

theorem reading_limit : Tendsto (fun n => (refining s q v extra n).estimate (valueAt s j q v))
    atTop (𝓝 (amount s j q v)) :=
  tol_squeeze fun n => plan_reading s j q v extra (tol_pos n)

theorem flag_limit : Tendsto (fun n => (refining s q v extra n).estimate (fun u => u))
    atTop (𝓝 (log v.resPrime.val)) :=
  tol_squeeze fun n => plan_flag s q v extra (tol_pos n)

theorem refining_ratio (n : ℕ) {I : Band} (hI : I ∈ (refining s q v extra n).parts) :
    (sample I:ℝ)/I.lo ≤ 1 + tol n :=
  plan_ratio s q v (tol_pos n) hI

end ErdosWoods.Comparison.Orders.Haar
