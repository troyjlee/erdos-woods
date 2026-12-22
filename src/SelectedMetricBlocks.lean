import SelectedMetricQuadratic
import SelectedMetricCoefficients

/-!
# Uniform conditioning of the integral auxiliary rows and the marked block
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E]

open Filter
variable {R ρ : Type} [Fintype R] [Fintype ρ]

def applyAt (σ : E →+* ℂ) (A : Matrix R R (𝓞 E)) : Matrix R R ℂ :=
  Matrix.of fun i j => σ (A i j : E)

def basic (σ : E →+* ℂ) (A : Matrix R R (𝓞 E)) (y : R → ℂ) :=
  2*quad y + quad ((applyAt σ A).mulVec y)

theorem approximate [DecidableEq R] (Q : (E →+* ℂ) → Matrix R R ℂ)
    (hc : ∀ σ i j, Q (ComplexEmbedding.conjugate σ) i j = conj (Q σ i j))
    (hq : ∀ σ, IsUnit (Q σ).det) :
    ∀ᶠ T : ℝ in atTop, ∃ A : Matrix R R (𝓞 E), ∀ σ y,
      T^2 * quad ((Q σ).mulVec y) / 4 ≤ basic σ A y ∧
      basic σ A y ≤ 3*T^2 * quad ((Q σ).mulVec y) := by
  let U (σ : E →+* ℂ) := (Fintype.card R:ℝ)^2 * (radius σ)^2
  have h : ∀ᶠ T : ℝ in atTop, ∀ σ, 4*(1+U σ)*cost (Q σ)⁻¹ ≤ T^2 := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [eventually_ge_atTop (4*(1+U σ)*cost (Q σ)⁻¹),eventually_ge_atTop 1]
      with T h h'
    exact h.trans (by nlinarith)
  filter_upwards [h] with T ht
  have hr (i j : R) : ∃ a : 𝓞 E, ∀ σ : E →+* ℂ,
      ‖σ (a:E) - (T:ℂ)*Q σ i j‖ ≤ radius σ :=
    round (fun σ => (T:ℂ)*Q σ i j) (fun σ => by simp only [hc,map_mul,Complex.conj_ofReal])
  choose A hA using hr
  refine ⟨Matrix.of A,fun σ => compare _ _ (hq σ) ?_⟩
  have he : cost (applyAt σ (Matrix.of A) - T • Q σ) ≤ U σ :=
    cost_entry_bound (U:=radius σ) (fun i j => by
      simpa only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,applyAt,Matrix.of_apply]
        using hA i j σ)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num))
    (cost_nonneg _)).trans (ht σ)

def marked (L : ρ → R → E) (b : ρ → ℝ) (σ : E →+* ℂ) (a : ρ → 𝓞 E) (y : R → ℂ) :=
  ∑ i, exp (-2 * b i) * ‖∑ k, σ ((a i:E)*L i k) * y k‖^2

theorem row_price {u T b Λ : ℝ} (hu : 0 ≤ u) (hΛ : 0 < Λ)
    (h : u ≤ T * (exp b / Λ)) :
    exp (-2*b) * u^2 ≤ T^2 / Λ^2 := by
  rw [show -2*b = -(b+b) by ring,exp_neg,exp_add,← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

omit [NumberField E] in
theorem marked_bound (L : ρ → R → E) (b : ρ → ℝ) (σ : E →+* ℂ) (a : ρ → 𝓞 E)
    (y : R → ℂ) {T Λ Z : ℝ} (hΛ : 0 < Λ)
    (ha : ∀ i, ‖σ (a i:E)‖ ≤ T * (exp (b i) / Λ))
    (hf : ∑ i, ‖∑ k, σ (L i k)*y k‖^2 ≤ Λ^2 * Z) :
    marked L b σ a y ≤ T^2 * Z := by
  calc
    _ ≤ (T^2/Λ^2) * ∑ i, ‖∑ k, σ (L i k)*y k‖^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simp only [map_mul,mul_assoc,← mul_sum,norm_mul,mul_pow]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (row_price (norm_nonneg _) hΛ (ha i)) (sq_nonneg _)
    _ ≤ (T^2/Λ^2) * (Λ^2 * Z) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by field_simp

#print axioms approximate
#print axioms marked_bound
end ErdosWoods.Comparison.Orders.Metric
