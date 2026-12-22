import SelectedCascadePatchG
/-! Trace and quadratic values of a disjoint union of gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Matrix Jacobi Jacobi.Trail
namespace Gauge

variable {D I : Type} {Y : I → Type}
  [Fintype D] [Fintype I] [∀ i, Fintype (Y i)]
  (e : (Σ i, Y i) ≃ D) {b : D → Band}


variable (G : ∀ i, Gauge (fun x : Y i => b (e ⟨i,x⟩)))

theorem patch_trace : (∑ x, (patch e G).G x x) = ∑ i, ∑ x, (G i).G x x := by
  rw [← e.sum_comp, Fintype.sum_sigma]
  simp only [patch,spread_here]

theorem patch_value (z : D → ℂ) :
    (patch e G).value z = ∑ i, (G i).value (fun x => z (e ⟨i,x⟩)) := by
  unfold value
  rw [←e.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [←e.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [patch,spread_here]
  intro j hj
  exact sum_eq_zero fun y _ => by simp [patch,spread_there e _ (Ne.symm hj)]

theorem patch_moment {X : Type} [Finite X] (z : X → D → ℂ) :
    (patch e G).moment z = ∑ i, (G i).moment (fun x y => z x (e ⟨i,y⟩)) := by
  simp only [moment,patch_trace,patch_value,expect_sum_comm,←sum_div,←sum_add_distrib]

#print axioms patch_moment
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
