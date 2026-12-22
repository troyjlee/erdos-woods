import SpectralOppositeBudget
import SpectralPairedLogs
import SpectralUniformLogs

/-!
# The true reverse prediction satisfies the comparison estimate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Paired
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (U : Matrix R R (𝓞 K)) (S : R → ℝ) (h : R → ℝ) (H : ℝ)

variable {M : Matrix R R (𝓞 K)} {A : Type} [Fintype A] {q : A → R → ℕ}
  {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {S h H} {ε G : ℝ} {Q : R → ℕ}
  (D : Opposite M S q f B h H ε G Q)

omit [Fintype A] in
theorem log_sum_le (hs : ∀ i, 0 < S i) (i : R) :
    (∑ σ, logs (D.T*M) S (Sum.inl i) σ) ≤
      Opposite.logs M S i + Module.finrank ℚ K * log (Q i) + Module.finrank ℚ K * ε := by
  refine le_trans (sum_le_sum fun σ _ => forecast D hs σ i) ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card,Opposite.logs]
  exact le_rfl

omit [Fintype A] in
theorem upper (hs : ∀ i, 0 < S i) (hh : ∀ i, h i ≤ H) (b : ℝ)
    {r : R ⊕ R → ℝ} (hr : ∀ i, r (Sum.inl i) = ∑ σ, logs (D.T*M) S (Sum.inl i) σ) :
    (∑ i, depth h H i * (b + r i)) ≤
      backward (Opposite.logs M S) h H b (fun i => Module.finrank ℚ K * log (Q i))
        (Module.finrank ℚ K * ε) := by
  rw [Fintype.sum_sum_type,backward]
  simp only [depth,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,hr]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hh i))
  linarith only [log_sum_le D hs i]

omit [NumberField K] in
theorem uniform {g : ℝ} (hu : Short U (exp (g^4)))
    (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ g)
    (hg : 1 ≤ g) (hi : Fintype.card (R ⊕ R) ≤ g) (i : R ⊕ R) (σ : K →+* ℂ) :
    |logs U S i σ| ≤ 4*g^5 := by
  let := order R
  refine uniform_log _ _ σ (det_for U _) (scales_pos S hs)
    (bounded U (Real.one_le_exp (by positivity)) hu) ?_ hg hi i
  rintro (k|k)
  · simpa [scales] using (zero_le_one.trans hg)
  · exact hS k

#print axioms upper
#print axioms uniform

end ErdosWoods.Comparison.Orders.Metric.Paired
