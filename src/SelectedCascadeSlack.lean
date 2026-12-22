import SelectedCascadeError
/-! A strict bound at the limit controls every test for all sufficiently late approximants. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

open Filter Topology

theorem uniform_test {w : ℕ → D → ℂ} {Z : ℕ → Matrix D D ℂ}
    {v : D → ℂ} {W : Matrix D D ℂ} {H : ℕ → ℝ} {A ε t : ℝ}
    (hw : Tendsto w atTop (𝓝 v)) (hz : Tendsto Z atTop (𝓝 W))
    (hh : Tendsto H atTop (𝓝 A)) (hε : 0 < ε) (ht : 0 < t)
    (h : ∀ x, test v W x + t*size x ≤ A) :
    ∀ᶠ n in atTop, ∀ x, test (w n) (Z n) x ≤ H n + ε := by
  let b := (Fintype.card D : ℝ)
  let δ := min t (ε/2) / (1+b)
  have hδ : 0 < δ := by unfold δ b; positivity
  have he : δ * (1+b) = min t (ε/2) := div_mul_cancel₀ _ (by unfold b; positivity)
  have h₁ : ∀ᶠ n in atTop, ∀ i, ‖w n i-v i‖ ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    have hi := ((tendsto_pi_nhds.mp hw i).sub_const (v i)).norm
    rw [sub_self,norm_zero] at hi
    exact hi.eventually (ge_mem_nhds hδ)
  have h₂ : ∀ᶠ n in atTop, ∀ i j, ‖W i j-Z n i j‖ ≤ δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hi := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz i) j).const_sub (W i j)).norm
    rw [sub_self,norm_zero] at hi
    exact hi.eventually (ge_mem_nhds hδ)
  filter_upwards [h₁,h₂,hh.eventually (lt_mem_nhds (show A-ε/2 < A by linarith))]
    with n hn hm hcost
  intro x
  have hs : 0 ≤ size x := by rw [size_eq]; positivity
  have hc : δ * Fintype.card D ≤ ε/2 := by
    change δ*b ≤ _
    linarith only [he,min_le_right t (ε/2),hδ]
  have hh' : δ*(1+b)*size x ≤ t*size x :=
    mul_le_mul_of_nonneg_right (he.le.trans (min_le_left ..)) hs
  unfold b at hh'
  linarith only [h x,hcost,hc,hh',approx_err (hn) (hm) x]

#print axioms uniform_test
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
