import SpectralPairedNorm

/-!
# Optimal triangular coefficients compatible with conjugation
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

omit [LinearOrder R] in
theorem blend_mean (c d : R → ℂ) :
    ‖blend M S σ (fun j => (c j + d j)/2)‖ ≤
      (‖blend M S σ c‖ + ‖blend M S σ d‖)/2 := by
  have he : blend M S σ (fun j => (c j + d j)/2) =
      (2:ℂ)⁻¹ • (blend M S σ c + blend M S σ d) := by
    simp only [blend,Finset.smul_sum,← Finset.sum_add_distrib,smul_smul,
      ←add_smul]
    exact sum_congr rfl fun _ _ => by ring_nf
  rw [he,norm_smul,norm_inv,Complex.norm_ofNat,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two

omit [LinearOrder R] in
theorem conjugate_twice :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ := by
  ext x
  simp [ComplexEmbedding.conjugate]

theorem paired_coeff (i : R) :
    ∃ c : (E →+* ℂ) → R → ℂ,
      (∀ σ, c σ i = 1) ∧ (∀ σ j, i < j → c σ j = 0) ∧
      (∀ σ j, c (ComplexEmbedding.conjugate σ) j = conj (c σ j)) ∧
      ∀ σ, ‖blend M S σ (c σ)‖ ≤ ‖perp (weighted M S σ) earlier i‖ := by
  choose c hi hl he using fun σ => blend_exact M S σ i
  let d (σ : E →+* ℂ) (j : R) := conj (c (ComplexEmbedding.conjugate σ) j)
  refine ⟨fun σ j => (c σ j + d σ j)/2,?_,?_,?_,?_⟩
  · intro τ
    simp [d,hi]
  · intro τ j hj
    simp [d,show ∀ σ, c σ j = 0 from fun σ => hl σ j hj]
  · intro τ j
    simp [d,map_ofNat,add_comm]
  · intro τ
    refine (blend_mean M S τ _ _).trans ?_
    have hp := blend_conj M S (ComplexEmbedding.conjugate τ) (c (ComplexEmbedding.conjugate τ))
    rw [conjugate_twice] at hp
    rw [show ‖blend M S τ (d τ)‖ = _ from hp,he,he]
    linarith only [perp_pair M S τ i]

#print axioms paired_coeff

end ErdosWoods.Comparison.Orders.Metric
