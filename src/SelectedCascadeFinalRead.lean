import SelectedCascadeApproach
/-! Continuity of the frozen rows and output of the expanding correction. -/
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

namespace Trail
variable {N : ℕ}

variable {B : Board D} {R : Type} [CommRing R]

namespace Kit

open Filter Topology

namespace Approaches
variable {H : ℕ → Kit D N ℂ} {k : Kit D N ℂ} (g : Approaches H k)
  {w x y z : ℕ → Point D N → ℂ} {v a b u : Point D N → ℂ}
  {δ : ℕ → ℂ} {e : ℂ} (hw : Tendsto w atTop (𝓝 v)) (hδ : Tendsto δ atTop (𝓝 e))
  (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
  (hz : Tendsto z atTop (𝓝 u))

include g hw


include hx hy hz

theorem plus (B : Board D) (d) :
    Tendsto (fun n => (H n).plus B (w n) (x n) (y n) (z n) d) atTop
      (𝓝 (k.plus B v a b u d)) := by
  simp only [Kit.plus]
  exact (tendsto_finsetSum _ fun i _ => (g.low _ (dst i)).mul (tendsto_pi_nhds.mp hz _)).add
    (tendsto_finsetSum _ fun t _ => g.reflect hw hx hy hz B t _)

include hδ

theorem row (B : Board D) (d) :
    Tendsto (fun n => (H n).row B (w n) (δ n) (x n) (y n) (z n) d) atTop
      (𝓝 (k.row B v e a b u d)) := by
  simp only [Kit.row,mulVec,dotProduct]
  exact (tendsto_pi_nhds.mp hz _).add (hδ.mul (tendsto_finsetSum _
    fun i _ => (g.first d i).mul (g.plus hw hx hy hz B i)))

omit hw hx hy hz [Fintype D] in
theorem top (d j) : Tendsto (fun n => (H n).top (δ n) d j) atTop (𝓝 (k.top e d j)) := by
  simp only [Kit.top]
  split
  · exact tendsto_const_nhds
  exact hδ.mul ((g.front d).mul (g.low _ _))

omit hz in
theorem output (B : Board D) :
    Tendsto (fun n => (H n).output B (w n) (δ n) (x n) (y n)) atTop
      (𝓝 (k.output B v e a b)) := by
  refine tendsto_pi_nhds.mpr fun d => ?_
  simp only [Kit.output,reading]
  exact (tendsto_pi_nhds.mp hw _).mul (tendsto_finsetSum _
    fun j _ => (g.top hδ d j).mul (g.row hw hδ hx hy (g.signal hw hδ hx hy B) B j))

omit hx hy hz [Fintype D] in
theorem hessian :
    Tendsto (fun n => (H n).hessian (w n) (δ n)) atTop (𝓝 (k.hessian v e)) := by
  refine tendsto_pi_nhds.mpr fun d => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Kit.hessian,of_apply]
  exact ((hδ.mul ((g.front d).mul (tendsto_pi_nhds.mp hw _))).mul (g.all _ _)).mul
    ((g.front j).mul (tendsto_pi_nhds.mp hw _))

end Approaches
#print axioms Approaches.output
end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
