import SpectralRowNorm

/-!
# Uniform log prediction bounds for every admissible tensor factor
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical
variable {I K : Type} [Field K] [NumberField K] [Fintype I] [LinearOrder I]
    (M : Matrix I I (𝓞 K)) (S : I → ℝ) (σ : K →+* ℂ)

variable {G : ℝ} (hm : M.det = 1) (hs : ∀ i, 0 < S i)
    (hM : Short M (exp (G^4))) (hS : ∀ i, |log (S i)| ≤ G)
    (hG : 1 ≤ G) (hi : Fintype.card I ≤ G)

include hm hs hM hS hG hi
omit [NumberField K]

theorem upper_log (i : I) : gs (weighted M S σ) earlier i ≤ 3*G^4 := by
  have h₀ := zero_le_one.trans hG
  have h₁ : G ≤ G^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ (4:ℕ))
  refine weighted_le_row _ _ _ hm hs i ?_
  have h (k : I) : ‖σ (M i k:K)‖^2 * (S k)^2 ≤ exp (2*(G^4+G)) := by
    have he : S k ≤ exp G := (Real.log_le_iff_le_exp (hs k)).mp (le_trans (le_abs_self _) (hS k))
    have hf : ‖σ (M i k:K)‖ ≤ exp (G^4) := hM σ i k
    rw [show 2*(G^4+G) = G^4+G+(G^4+G) by ring,exp_add,exp_add,←pow_two,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf _)
      (pow_le_pow_left₀ (hs k).le he _) (sq_nonneg _) (sq_nonneg _)
  refine le_trans (sum_le_sum fun k _ => h k) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card I:ℝ) ≤ exp G := hi.trans (le_trans (by linarith) (Real.add_one_le_exp G))
  refine le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le) ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem uniform_log (i : I) : |gs (weighted M S σ) earlier i| ≤ 4*G^5 := by
  have h₀ := zero_le_one.trans hG
  have h₁ : G ≤ G^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ (4:ℕ))
  have h₂ : G^4 ≤ G^5 := pow_le_pow_right₀ hG (by decide)
  have hD := upper_log M S σ hm hs hM hS hG hi
  refine abs_le.mpr ⟨?_,by linarith [hD i]⟩
  have he : (Fintype.card I:ℝ) * (-G) ≤ ∑ k, log (S k) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun k _ => (abs_le.mp (hS k)).1)
  refine le_trans ?_ (weighted_residual M S σ hm hs hD i)
  have ha := mul_le_mul hi h₁ h₀ h₀
  have hb := mul_le_mul_of_nonneg_right hi (pow_nonneg h₀ 4)
  linarith [pow_nonneg h₀ 4]

#print axioms uniform_log

end ErdosWoods.Comparison.Orders.Metric
