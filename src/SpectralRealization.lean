import SelectedMetricApprox

/-!
# Integral packet rows realizing a weighted column norm

Two families of unmarked rows supply the approximation matrix and
the identity. The identity gives a spanning set in every residue field.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open NumberField Finset Real Matrix
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E] {R ρ : Type} [Fintype R] [Fintype ρ]
  {L : ρ → R → E} {Q : (E →+* ℂ) → Matrix R R ℂ} {b : ρ → ℝ} {Λ : ℝ}

abbrev Augment (ρ R : Type) := ρ ⊕ (R ⊕ R)

def balance (b : ρ → ℝ) : Augment ρ R → ℝ := Sum.elim b (fun _ => 0)

def graph (Y : Augment ρ R → R → 𝓞 E) (b : ρ → ℝ)
    (σ : E →+* ℂ) (z : R → ℂ) :=
  (∑ k, ‖z k‖^2) + ∑ i, exp (-2 * balance (R:=R) b i) *
    ‖∑ k, σ (Y i k:E) * z k‖^2

structure Realization (L : ρ → R → E) (Q : (E →+* ℂ) → Matrix R R ℂ)
    (b : ρ → ℝ) (Λ : ℝ) where
  H : ℝ
  scalar : ρ → 𝓞 E
  Y : Augment ρ R → R → 𝓞 E
  ne : ∀ i, scalar i ≠ 0
  rows : ∀ i j, (Y (.inl i) j:E) = (scalar i:E)*L i j
  identity : ∀ j k, Y (.inr (.inr j)) k = if j = k then 1 else 0
  widths : ∀ (σ : E →+* ℂ) i, |log ‖σ (scalar i:E)‖ - (H + b i - log Λ)| ≤ 1
  approx : ∀ (σ : E →+* ℂ) (z : R → ℂ),
    exp (-2) * quad ((Q σ).mulVec z) ≤ exp (-2*H) * graph Y b σ z ∧
      exp (-2*H) * graph Y b σ z ≤ exp 2 * quad ((Q σ).mulVec z)

theorem realize [DecidableEq R] (L : ρ → R → E) (Q : (E →+* ℂ) → Matrix R R ℂ) (b : ρ → ℝ)
    (hΛ : 0 < Λ)
    (hc : ∀ σ i j, Q (ComplexEmbedding.conjugate σ) i j = conj (Q σ i j))
    (hq : ∀ σ, IsUnit (Q σ).det)
    (hf : ∀ (σ : E →+* ℂ) (y : R → ℂ), ∑ i, ‖∑ k, σ (L i k)*y k‖^2 ≤
      Λ^2 * ∑ k, ‖∑ j, Q σ k j * y j‖^2) :
    Nonempty (Realization L Q b Λ) := by
  obtain ⟨H,a,A,ha,hL,hw,hm⟩ := approx L Q b hΛ hc hq hf
  let Y : Augment ρ R → R → 𝓞 E :=
    Sum.elim (fun i j => ⟨(a i:E) * L i j,hL i j⟩)
      (Sum.elim (fun i j => A i j) (fun i j => if i = j then 1 else 0))
  refine ⟨H,a,Y,ha,fun _ _ => rfl,fun i j => ?_,hw,fun σ z => ?_⟩
  · change (if i = j then (1:𝓞 E) else 0) = _
    by_cases h : i = j <;> simp [h]
  have h : graph Y b σ z =
      2*(∑ j, ‖z j‖^2) + (∑ k, ‖∑ j, σ (A k j:E) * z j‖^2) +
        ∑ i, exp (-2*b i) * ‖∑ k, σ ((a i:E)*L i k) * z k‖^2 := by
    have e0 (i : ρ) (j : R) : (Y (.inl i) j:E) = (a i:E) * L i j := rfl
    have e1 (i j : R) : Y (.inr (.inl i)) j = A i j := rfl
    have e2 (i j : R) : Y (.inr (.inr i)) j = if i = j then 1 else 0 := rfl
    simp [graph,Fintype.sum_sum_type,balance,e0,e1,e2,apply_ite,ite_mul]
    ring
  rw [h]
  exact hm σ z

#print axioms realize
end ErdosWoods.Comparison.Orders.Metric
