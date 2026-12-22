import SelectedCascadeSlack
/-! Continuity of the holomorphic price on strict contraction families. -/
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

namespace Gate
variable (G : Gate D)

theorem lim_move {α : Type} {l : Filter α} {R : α → Matrix D D ℂ} {x : α → D → ℂ}
    {M : Matrix D D ℂ} {h : D → ℂ}
    (hR : Tendsto R l (𝓝 M)) (hx : Tendsto x l (𝓝 h)) :
    Tendsto (fun n => R n *ᵥ x n) l (𝓝 (M *ᵥ h)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [mulVec,dotProduct]
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i) j).mul (tendsto_pi_nhds.mp hx j)

theorem wrap_cont : Continuous G.wrap := by
  unfold wrap
  fun_prop

theorem drive_cont : Continuous (fun h => G.drive h 0) := by
  apply continuous_pi
  intro i
  cases i <;> simp only [drive,Sum.elim_inl,Sum.elim_inr,mulVec,dotProduct,Pi.add_apply,
    Pi.sub_apply,Pi.star_apply] <;> fun_prop

variable {α : Type} {l : Filter α} {R : α → Matrix D D ℂ} {x : α → D → ℂ}
  {M : Matrix D D ℂ} {h : D → ℂ}

theorem run_limit {r : ℝ} (d : Damping M r)
    (hR : Tendsto R l (𝓝 M)) (hx : Tendsto x l (𝓝 h)) :
    Tendsto (fun n => G.run (R n) (x n) 0) l (𝓝 (G.run M h 0)) := by
  have hu : ContinuousAt Inv.inv (1-G.wrap M) := by
    apply continuousAt_matrix_inv
    simpa only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      using (continuousAt_inv₀ (G.admissible d).ne_zero)
  unfold run
  exact lim_move (hu.tendsto.comp (((G.wrap_cont.tendsto M).comp hR).const_sub 1))
    ((G.drive_cont.tendsto h).comp hx)

theorem amount_limit {y z : α → D → ℂ} {w u : D → ℂ}
    (hR : Tendsto R l (𝓝 M)) (hx : Tendsto x l (𝓝 h))
    (hy : Tendsto y l (𝓝 w)) (hz : Tendsto z l (𝓝 u)) :
    Tendsto (fun n => amount (R n) (x n) (y n) (z n)) l (𝓝 (amount M h w u)) := by
  unfold amount
  exact (tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp hx.star i).mul
    (tendsto_pi_nhds.mp (lim_move hR hy) i))).add (tendsto_finsetSum _
      (fun i _ => (tendsto_pi_nhds.mp hx i).mul (tendsto_pi_nhds.mp hz i)))

theorem potential_limit {r : ℝ} (d : Damping M r)
    (hR : Tendsto R l (𝓝 M)) (hx : Tendsto x l (𝓝 h)) :
    Tendsto (fun n => G.potential (R n) (x n)) l (𝓝 (G.potential M h)) := by
  have hf := tendsto_pi_nhds.mp (G.run_limit d hR hx)
  exact amount_limit hR hx (tendsto_pi_nhds.mpr fun i => hf (.inl i))
    (tendsto_pi_nhds.mpr fun i => hf (.inr i))

end Gate
#print axioms Gate.potential_limit
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
