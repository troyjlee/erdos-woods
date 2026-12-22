import SpectralActiveSlots
import SpectralBoxScale

/-!
# Identify the real price of each leaf with its frequency matrix
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration Cascade
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  (u : Board E F → ℕ) {c : ℝ} (hc : 0 < c)
namespace Active

variable [IsGalois ℚ E] (σ : E →+* ℂ)

theorem fee_pair (i j : Slots u) :
    feePair σ (label u) (bands u hc) i j =
      -atCost F (starAuto σ) i.val j.val / c := by
  obtain ⟨h₁,h₂⟩ := Axis.both_scale i.val.2.val j.val.2.val hc
  unfold feePair bands
  rw [h₁,h₂]
  simp only [label,atCost,neg_neg,add_div,ite_div,zero_div,shell,Axis.box,one_div]
  congr! 4

variable (hu : ∀ x, u x ≤ 1)
include hu

theorem arch :
    archFee σ (label u) (bands u hc) = Cost.form (atCost F (starAuto σ)) u / c := by
  simp only [archFee,fee_pair,←sum_div,sum_neg_distrib]
  rw [pair u hu (atCost F (starAuto σ))]
  rfl

theorem price :
    meanFee (label u) (bands u hc) = Cost.form (frequencyCost F) u / c := by
  rw [meanFee,expect_eq_sum_div_card,card_univ,Embeddings.card]
  simp only [arch u hc _ hu,← sum_div]
  rw [div_right_comm]
  congr 1
  have eq := frequency_form F (Function.curry u)
  rw [Function.uncurry_curry] at eq
  rw [eq]
  simp only [meanGamma,←atCost_form,Function.uncurry_curry]

#print axioms price
end Active

end ErdosWoods.Comparison.Orders.Radicals
