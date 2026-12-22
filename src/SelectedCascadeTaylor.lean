import SelectedCascadeCauchy
/-! A uniform bound on all Taylor truncations beyond a fixed cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

open Filter Topology

def recFac (j : ℕ) : ℂ := (j.factorial:ℂ)⁻¹

def Covers (M : ℝ) (n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ M → ‖∑ j ∈ range n, z^j / j.factorial‖ ≤ exp (z.re + 1)

theorem covers (M : ℝ) : ∀ᶠ n in atTop, Covers M n := by
  let step (x : ℝ) (n : ℕ) := ∑ j ∈ range n, x^j / j.factorial
  have tail (x : ℝ) : Tendsto (step x) atTop (𝓝 (exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  filter_upwards [(tail M).eventually (lt_mem_nhds (show exp M - exp (-M) < exp M by
    exact sub_lt_self _ (exp_pos _)))] with n hn
  intro z hz
  have he : exp ‖z‖ - step ‖z‖ n ≤ exp M - step M n := by
    refine le_of_tendsto_of_tendsto ((tail ‖z‖).sub_const _) ((tail M).sub_const _) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [step,sum_range_sub_sum_range hm]
    exact sum_le_sum fun j _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
  have he' : ‖Complex.exp z - ∑ j ∈ range n, z^j / j.factorial‖ ≤ exp z.re :=
    calc
      _ ≤ exp ‖z‖ - step ‖z‖ n := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z n
      _ ≤ exp M - step M n := he
      _ ≤ exp (-M) := by linarith
      _ ≤ exp z.re := exp_le_exp.mpr (by linarith [z.abs_re_le_norm,neg_le_abs z.re])

  rw [norm_sub_rev] at he'
  have H := norm_sub_norm_le (∑ j ∈ range n, z^j / j.factorial) (Complex.exp z)
  rw [Complex.norm_exp] at H
  rw [exp_add]
  nlinarith [exp_one_gt_two,exp_pos z.re]

omit [Fintype D] in
theorem eval_series {M : ℝ} {n : ℕ} (h : Covers M n) (x : D → ℂ)
    (p : MvPolynomial D ℂ) (hp : ‖eval x p‖ ≤ M) :
    ‖eval x (series n recFac p)‖ ≤ exp ((eval x p).re + 1) := by
  simp only [series,map_sum,map_mul,eval_C,map_pow,recFac]
  have ht := h _ hp
  simp_rw [←Fin.sum_univ_eq_sum_range _ n,div_eq_mul_inv,mul_comm _ (_:ℂ)⁻¹] at ht
  exact ht

theorem eval_quadratic (x : D → ℂ) (B : Matrix D D ℂ) :
    eval x (quadratic B) = x ⬝ᵥ B *ᵥ x := by
  simp only [quadratic,map_sum,map_mul,eval_C,eval_X,dotProduct,Matrix.mulVec,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

#print axioms covers
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
