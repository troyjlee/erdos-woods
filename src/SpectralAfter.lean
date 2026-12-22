import SpectralGraphRows

/-!
# Residual lengths on a graph with arbitrary earlier output rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I R : Type} [Fintype I] [Fintype R]
  {E : Type} [Field E] [NumberField E] (Y : I → R → 𝓞 E) (b : I → ℝ)
  (A : Matrix R R (𝓞 E)) (σ : E →+* ℂ)

variable {p : I ⊕ R → Finset (I ⊕ R)} {q : R → Finset R} {j : R}

structure After (p : I ⊕ R → Finset (I ⊕ R)) (q : R → Finset R) (j : R) : Prop where
  all : ∀ i, Sum.inl i ∈ p (.inr j)
  rows : ∀ k, Sum.inr k ∈ p (.inr j) ↔ k ∈ q j

omit [NumberField E] in
theorem onGraph_quad (z : R → ℂ) :
    quad (onGraph Y b σ z) = quad z +
      ∑ i, exp (-2 * b i) * ‖∑ k, σ (Y i k:E) * z k‖ ^ 2 := by
  rw [quad,Fintype.sum_sum_type,add_comm]
  refine congrArg (quad z + ·) (sum_congr rfl fun i _ => ?_)
  simp only [onGraph,Sum.elim_inl,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  rw [show -2*b i = -b i + -b i by ring,exp_add,sq (exp _)]

variable [DecidableEq I]

omit [NumberField E] in
theorem onGraph_zero (h : After p q j) {z : R → ℂ}
    (hz : ∀ i ∈ q j, mapped A σ i ⬝ᵥ z = 0) :
    ∀ i ∈ p (.inr j), weighted (stack Y A) (scales b) σ i ⬝ᵥ onGraph Y b σ z = 0 := by
  rintro (i|k) hi
  · exact ((kill_x Y b A σ _).mpr rfl) i
  · rw [stack_y]
    exact hz k ((h.rows k).mp hi)

omit [NumberField E] in
theorem after_iff (h : After p q j) {t : ℝ} (ht : 0 ≤ t) :
    ‖perp (weighted (stack Y A) (scales b) σ) p (.inr j)‖ ≤ t ↔
    ∀ z : R → ℂ, (∀ i ∈ q j, mapped A σ i ⬝ᵥ z = 0) →
      ‖mapped A σ j ⬝ᵥ z‖ ≤ t * √(quad (onGraph Y b σ z)) := by
  rw [perp_le_iff _ _ _ ht]
  refine ⟨fun f z hz => ?_,fun f x hx => ?_⟩
  · have he := f _ (onGraph_zero Y b A σ h hz)
    rw [stack_y] at he
    exact he
  have he := (kill_x Y b A σ x).mp (fun i => hx _ (h.all i))
  rw [stack_y]
  have hz (i : R) (hi : i ∈ q j) : mapped A σ i ⬝ᵥ (fun k => x (.inr k)) = 0 := by
    rw [← stack_y Y b A σ x i]
    exact hx _ ((h.rows i).mpr hi)
  exact (f _ hz).trans_eq (by rw [← he])

#print axioms after_iff

end ErdosWoods.Comparison.Orders.Metric
