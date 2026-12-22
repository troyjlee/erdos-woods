import SpectralMixedPivots
import SpectralForecastOrder

/-!
# The size of the mixed perturbation at every complex embedding
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Mixed
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 K)) (S : R → ℝ) (D : ℝ) (h : R → ℝ) (H : ℝ)

def loss := exp (-2 * D) / 2

theorem loss_pos : 0 < loss D := half_pos (exp_pos _)

theorem noise {s : ℝ} (hs : 1 ≤ s) (z : ℂ) :
    ‖z * (exp (-D):ℂ)‖^2 ≤ ‖z * (s : ℂ)‖^2 * exp (-2*D) := by
  have he : exp (-2*D) = exp (-D) ^ 2 := by rw [sq,←exp_add];congr 1;ring
  simp only [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hs))
    (sq_nonneg _)

omit [LinearOrder R] in
theorem noisy_sum (hs : ∀ i, 1 ≤ S i) (z : R → ℂ) {g : ℝ}
    (hz : (∑ i, ‖z i * (S i:ℂ)‖^2) ≤ exp (2*g)) :
    (∑ i, ‖z i * (S i:ℂ)‖^2) + (∑ i, ‖z i * (exp (-D):ℂ)‖^2) ≤
      exp (2*(g+loss D)) := by
  have he := sum_le_sum (s:=univ) fun i _ => noise D (hs i) (z i)
  rw [←sum_mul] at he
  refine (add_le_add hz (he.trans (mul_le_mul_of_nonneg_right hz (exp_pos _).le))).trans ?_
  rw [mul_add,exp_add,←mul_one_add]
  exact mul_le_mul_of_nonneg_left (by
    rw [loss,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),add_comm]
    exact Real.add_one_le_exp _) (exp_pos _).le

def logs (i : R ⊕ R) (σ : K →+* ℂ) :=
  gs (weighted (extend M) (scales S D) σ) prior i

omit [NumberField K] in
theorem active (hm : M.det = 1) (hs : ∀ i, 1 ≤ S i) (i : R) (σ : K →+* ℂ) :
    logs M S D (Sum.inl i) σ ≤ gs (weighted M S σ) earlier i + loss D := by
  let := order R
  obtain ⟨c,hc,he⟩ := prediction M S σ earlier i
  let b : R ⊕ R → ℂ := Sum.elim c (fun _ => 0)
  have hb (j : R ⊕ R) (hj : j ∉ prior (Sum.inl i)) : b j = 0 := by
    rcases j with j|j
    · exact hc j fun hh => hj ((mem_prior ..).mpr (Sum.Lex.inl_lt_inl_iff.mpr (mem_earlier.mp hh)))
    · rfl
  refine weighted_forecast (extend M) (scales S D) σ (det_for M hm _)
    (positive S D hs) _ b hb ?_
  have ha := noisy_sum S D hs (fun k => σ (M i k:K) - ∑ j, c j * σ (M j k:K)) he
  simpa only [Fintype.sum_sum_type,extend,scales,b,Sum.elim_inl,Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,zero_mul,sum_const_zero,add_zero] using ha

#print axioms active

end ErdosWoods.Comparison.Orders.Metric.Mixed
