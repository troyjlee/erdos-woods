import SpectralDualNorm
import SpectralWeighted

/-!
# Column description of the graph after all difference readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I R : Type} [Fintype I] [Fintype R]
  {E : Type} [Field E] [NumberField E] (Y : I → R → 𝓞 E) (b : I → ℝ)
  (A : Matrix R R (𝓞 E)) (σ : E →+* ℂ)

def scales : I ⊕ R → ℝ := Sum.elim (fun i => exp (b i)) (fun _ => 1)

def stack [DecidableEq I] : Matrix (I ⊕ R) (I ⊕ R) (𝓞 E) :=
  fromBlocks 1 (-Matrix.of Y) 0 A

def mapped : Matrix R R ℂ := (σ.comp (algebraMap (𝓞 E) E)).mapMatrix A

def onGraph (z : R → ℂ) : I ⊕ R → ℂ :=
  Sum.elim (fun i => (exp (-b i):ℂ) * (∑ k, σ (Y i k:E) * z k)) z

omit [Fintype I] [Fintype R] in
theorem scales_positive (i : I ⊕ R) : 0 < scales b i := by
  cases i <;> simp [scales,exp_pos]

omit [NumberField E] in
theorem mapped_apply (i j : R) : mapped A σ i j = σ (A i j:E) := rfl

variable [DecidableEq I]

omit [NumberField E] in
theorem stack_det [DecidableEq R] (h : A.det = 1) : (stack Y A).det = 1 := by
  rw [stack, det_fromBlocks_zero₂₁,det_one,h,one_mul]

omit [NumberField E] in
theorem stack_x (x : I ⊕ R → ℂ) (i : I) :
    weighted (stack Y A) (scales b) σ (.inl i) ⬝ᵥ x =
      (exp (b i):ℂ) * x (.inl i) - ∑ k, σ (Y i k:E) * x (.inr k) := by
  simp [weighted,stack,scales,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,
    Finset.sum_neg_distrib,sub_eq_add_neg]

omit [NumberField E] in
theorem stack_y (x : I ⊕ R → ℂ) (i : R) :
    weighted (stack Y A) (scales b) σ (.inr i) ⬝ᵥ x =
      mapped A σ i ⬝ᵥ (fun k => x (.inr k)) := by
  simp [weighted,stack,scales,dotProduct,Fintype.sum_sum_type,mapped_apply]

omit [NumberField E] in
theorem kill_x (x : I ⊕ R → ℂ) :
    (∀ i, weighted (stack Y A) (scales b) σ (.inl i) ⬝ᵥ x = 0) ↔
    x = onGraph Y b σ (fun k => x (.inr k)) := by
  have ht (i : I) : weighted (stack Y A) (scales b) σ (.inl i) ⬝ᵥ x = 0 ↔
      x (.inl i) = onGraph Y b σ (fun k => x (.inr k)) (.inl i) := by
    rw [stack_x,sub_eq_zero]
    simp only [onGraph,Sum.elim_inl,exp_neg,Complex.ofReal_inv]
    have h : (exp (b i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
    conv_rhs => rw [← mul_right_inj' h,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  simp only [ht,funext_iff,Sum.forall]
  simp [onGraph]

#print axioms kill_x

end ErdosWoods.Comparison.Orders.Metric
