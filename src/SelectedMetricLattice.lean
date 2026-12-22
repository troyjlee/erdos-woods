import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Uniform approximation on the conjugation-compatible archimedean subspace

In integral basis coordinates conjugation-compatible tuples have real
coefficients. Flooring those coefficients puts every such tuple within
a fixed distance of a single algebraic integer in all embeddings.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E]

abbrev Ind (E : Type) [Field E] [NumberField E] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 E)

def radius (σ : E →+* ℂ) := ∑ i : Ind E, ‖σ (integralBasis E i)‖

theorem decompose (f : (E →+* ℂ) → ℂ)
    (hf : ∀ σ, f (ComplexEmbedding.conjugate σ) = conj (f σ)) :
    ∃ x : Ind E → ℝ, ∀ σ, ∑ i, (x i:ℂ) * σ (integralBasis E i) = f σ := by
  let c := (canonicalEmbedding.latticeBasis E).repr f
  have h (σ : E →+* ℂ) :
      ∑ i : Ind E, c i * σ (integralBasis E i) = f σ := by
    simpa only [c,Finset.sum_apply,Pi.smul_apply,canonicalEmbedding.latticeBasis_apply,
      canonicalEmbedding.apply_at,smul_eq_mul] using
        congrFun ((canonicalEmbedding.latticeBasis E).sum_repr f) σ
  refine ⟨fun i => (c i).re, fun σ => ?_⟩
  have g := congrArg (starRingEnd ℂ) (h (ComplexEmbedding.conjugate σ))
  simp only [hf,ComplexEmbedding.conjugate_coe_eq,map_sum,map_mul,
    starRingEnd_self_apply] at g
  have e := congrArg₂ (· + ·) (h σ) g
  rw [← sum_add_distrib] at e
  simp only [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc,← mul_sum] at e
  linear_combination (norm:=ring) e/2

theorem round (f : (E →+* ℂ) → ℂ)
    (hf : ∀ σ, f (ComplexEmbedding.conjugate σ) = conj (f σ)) :
    ∃ a : 𝓞 E, ∀ σ : E →+* ℂ, ‖σ (a:E) - f σ‖ ≤ radius σ := by
  obtain ⟨x,hx⟩ := decompose f hf
  let a : 𝓞 E := ∑ i, ⌊x i⌋ * RingOfIntegers.basis E i
  refine ⟨a,fun σ => ?_⟩
  change ‖σ (algebraMap (𝓞 E) E a) - _‖ ≤ _
  rw [← hx σ]
  simp only [a,map_sum,map_mul,map_intCast,← integralBasis_apply,← sum_sub_distrib,← sub_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

#print axioms round
end ErdosWoods.Comparison.Orders.Metric
