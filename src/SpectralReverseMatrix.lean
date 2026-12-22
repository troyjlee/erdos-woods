import SpectralPairedCoeff
import SelectedMetricLattice

/-!
# Integral reverse rows at prescribed diagonal denominators
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

structure Fitted where
  c : (E →+* ℂ) → R → R → ℂ
  one : ∀ σ i, c σ i i = 1
  zero : ∀ σ i j, i < j → c σ i j = 0
  paired : ∀ σ i j, c (ComplexEmbedding.conjugate σ) i j = conj (c σ i j)
  optimal : ∀ σ i, ‖blend M S σ (c σ i)‖ ≤ ‖perp (weighted M S σ) earlier i‖

omit [NumberField E] in
theorem fitted : Nonempty (Fitted M S) := by
  choose c hd hl hc he using paired_coeff M S
  exact ⟨fun σ i j => c i σ j,fun σ i => hd i σ,fun σ i => hl i σ,
    fun σ i => hc i σ,fun σ i => he i σ⟩

namespace Fitted
variable {M S} (F : Fitted M S) (Q : R → ℕ)

theorem entry (i j : R) :
    ∃ a : 𝓞 E, (i = j → a = Q i) ∧ (i < j → a = 0) ∧
      ∀ σ : E →+* ℂ, ‖σ (a:E) - (Q i:ℂ) * F.c σ i j‖ ≤ radius σ := by
  have hn (τ : E →+* ℂ) : 0 ≤ radius τ := by unfold radius; positivity
  rcases lt_trichotomy i j with h|rfl|h
  · refine ⟨0,fun e => (h.ne e).elim,fun _ => rfl,fun σ => ?_⟩
    simpa [F.zero σ i j h] using hn σ
  · refine ⟨Q i,fun _ => rfl,fun h => h.false.elim,fun σ => ?_⟩
    simpa [F.one] using hn σ
  obtain ⟨a,ha⟩ := round (fun σ : E →+* ℂ => (Q i:ℂ)*F.c σ i j)
    (by intro σ; simp [F.paired])
  exact ⟨a,fun e => (h.ne' e).elim,fun he => (h.not_gt he).elim,ha⟩

def reverseMatrix : Matrix R R (𝓞 E) :=
  Matrix.of fun i j => (F.entry Q i j).choose

theorem lower : (F.reverseMatrix Q).IsLowerTriangular :=
  fun {i j} h => (F.entry Q i j).choose_spec.2.1 h

theorem diagonal (i : R) : F.reverseMatrix Q i i = Q i :=
  (F.entry Q i i).choose_spec.1 rfl

theorem near (i j : R) :
    ‖σ (F.reverseMatrix Q i j:E) - (Q i:ℂ) * F.c σ i j‖ ≤ radius σ :=
  (F.entry Q i j).choose_spec.2.2 σ

theorem regular (h : ∀ i, Q i ≠ 0) : (F.reverseMatrix Q).det ≠ 0 := by
  rw [det_of_isLowerTriangular _ (F.lower Q)]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [F.diagonal]
  exact Nat.cast_ne_zero.mpr (h i)

#print axioms regular
end Fitted

end ErdosWoods.Comparison.Orders.Metric
