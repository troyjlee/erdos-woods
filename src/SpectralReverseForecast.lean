import SpectralReverseError

/-!
# Prediction for the reverse row with an independent unit coordinate

Only an upper bound is needed for the reverse test. Estimate every row
before projecting onto the preceding rows. This avoids any uniformity
assumption about the Gram determinants of the approximate basis.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

namespace Fitted
variable {M S} (F : Fitted M S) (Q : R → ℕ)

theorem slack {ε : ℝ} (hε : 0 < ε) (hm : M.det = 1) (hs : ∀ i, 0 < S i) :
    ∀ᶠ G : ℝ in atTop, ∀ τ : E →+* ℂ, ∀ i : R,
      allowance M S τ + 1 ≤ G * ‖perp (weighted M S τ) earlier i‖ * ε := by
  refine eventually_all.mpr fun τ => eventually_all.mpr fun i => ?_
  have hr := perp_pos _ (weighted_ne M S τ hm hs) i
  filter_upwards [eventually_ge_atTop
    ((allowance M S τ + 1) / (‖perp (weighted M S τ) earlier i‖ * ε))] with G h
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos hr hε)).mp h

theorem row_estimate {ε : ℝ} (i : R) (hp : 0 < Q i) (hm : M.det = 1) (hs : ∀ j, 0 < S j)
    (hh : allowance M S σ + 1 ≤ Q i * ‖perp (weighted M S σ) earlier i‖ * ε) :
    (∑ k, ‖σ ((F.reverseMatrix Q * M) i k:E)‖^2 * (S k)^2) + 1 ≤
      exp (2 * (gs (weighted M S σ) earlier i + log (Q i) + ε)) := by
  rw [combined,show (2:ℝ) = (2:ℕ) by norm_num,exp_nat_mul]
  let r := ‖perp (weighted M S σ) earlier i‖
  have hr : 0 < r := perp_pos _ (weighted_ne M S σ hm hs) i
  let x := ‖blend M S σ (fun j => σ (F.reverseMatrix Q i j:E))‖
  have hx : 0 ≤ x := norm_nonneg _
  calc
    x^2 + 1 ≤ (x + 1)^2 := by nlinarith
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [exp_add,exp_add,gs,exp_log hr,exp_log (by positivity)]
      have h1 : x ≤ Q i * r + allowance M S σ := F.blend_bound σ Q i
      change allowance M S σ + 1 ≤ Q i * r * ε at hh
      linarith only [h1,hh,mul_le_mul_of_nonneg_left (add_one_le_exp ε)
        (show 0 ≤ r * (Q i:ℝ) by positivity)]

theorem forecast {ε : ℝ} (hε : 0 < ε) (hm : M.det = 1) (hs : ∀ j, 0 < S j) :
    ∀ᶠ G : ℝ in atTop, ∀ Q : R → ℕ, (∀ i, G < Q i) → ∀ τ : E →+* ℂ, ∀ i,
      (∑ k, ‖τ ((F.reverseMatrix Q * M) i k:E)‖^2 * (S k)^2) + 1 ≤
        exp (2 * (gs (weighted M S τ) earlier i + log (Q i) + ε)) := by
  filter_upwards [slack hε hm hs,eventually_ge_atTop 0] with G hg h0
  intro Q hQ τ i
  have hp : (0:ℝ) < Q i := h0.trans_lt (hQ i)
  apply F.row_estimate τ Q i (by exact_mod_cast hp) hm hs
  exact (hg τ i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hQ i).le (norm_nonneg _)) hε.le)

#print axioms forecast

end Fitted

end ErdosWoods.Comparison.Orders.Metric
