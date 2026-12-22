import SelectedCascadeDrift
/-! The two second moments under independent seed draws. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Noise
open Filter Topology
open scoped Seed

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (τ : F →+* ℂ)


variable {I U : Type} [DecidableEq I] [Fintype I] [Fintype U] [Nonempty U]

theorem single (i : I) (f : U → ℂ) :
    (𝔼 x : I → U, f (x i)) = 𝔼 a, f a := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i (fun _ => U)) _
    (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [←univ_product_univ,expect_product]
  simp

theorem pair {i j : I} (h : i ≠ j) (f g : U → ℂ) :
    (𝔼 x : I → U, f (x i) * g (x j)) = (𝔼 a, f a) * (𝔼 a, g a) := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i (fun _ => U)) _
    (fun p => f p.1 * g (p.2 ⟨j,h.symm⟩)) (fun _ => rfl)).trans ?_
  rw [←univ_product_univ,expect_product]
  simp_rw [←mul_expect,single (_ : {k // k ≠ i}) g]
  exact (expect_mul ..).symm

variable (b : ℝ) [Fintype (Seed b)]

theorem first :
    (𝔼 x : Seed b, τ (Seed.value F x)) = drift b 1 := by simpa using embedded τ b 1

theorem first_conj :
    (𝔼 x : Seed b, conj (τ (Seed.value F x))) = drift b 1 := by
  have h := congrArg (starRingEnd ℂ) (first τ b)
  simpa [expect_eq_sum_div_card] using h

def select (i : I) (x : I → Seed b) := τ (Seed.value F (x i))

theorem second (i j : I) :
    (𝔼 x, select τ b i x * select τ b j x) =
      if i = j then (drift b 2:ℂ) else (drift b 1:ℂ)^2 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [select,←sq]
    exact (single i (fun a : Seed b => τ (Seed.value F a)^2)).trans (embedded τ b 2)
  rw [ite_eq_right h]
  refine (pair h (fun a : Seed b => τ (Seed.value F a)) (fun a => τ (Seed.value F a))).trans ?_
  rw [first,sq]

theorem adjoint (i j : I) :
    (𝔼 x, conj (select τ b i x) * select τ b j x) =
      if i = j then (1:ℂ) else (drift b 1:ℂ)^2 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hu (x : I → Seed b) : conj (select τ b i x) * select τ b i x = 1 := by
      rw [select,←Complex.inv_eq_conj (Seed.norm_embedding_value ..),inv_mul_cancel₀]
      exact norm_ne_zero_iff.mp (by simp)
    simp_rw [hu,Fintype.expect_const]
  rw [ite_eq_right h]
  refine (pair h (fun a : Seed b => conj (τ (Seed.value F a))) (fun a => τ (Seed.value F a))).trans ?_
  rw [first,first_conj,sq]

#print axioms adjoint
end Noise
end ErdosWoods.Comparison.Orders.Cascade
