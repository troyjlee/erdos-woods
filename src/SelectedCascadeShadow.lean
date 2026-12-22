import SelectedCascadeFinalRead
/-! The sparse polynomial observations tend to the complex response and Hessian. -/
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

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

open Filter Topology MvPolynomial

variable {R : Type} [CommRing R] {c : R →+* ℂ} {g : Sheet B N}
  {Ω : (Point D N → ℂ) → Prop}
  {q : ℕ → Kit D N (MvPolynomial (Point D N) R)}
  (hq : g.Converges c Ω q)
  {n : ℕ → ℕ} {w : ℕ → Point D N → ℂ} {v : Point D N → ℂ}
  (hv : Ω v) (hn : Tendsto n atTop atTop) (hw : Tendsto w atTop (𝓝 v))

include hq hv hn hw

theorem Converges.limit :
    Kit.Approaches (fun i => (q (n i)).map (eval₂Hom c (w i))) (g.unitKit v) where
  up i j := hq.up i j hv hn hw
  low i j := hq.low i j hv hn hw
  fore i j := hq.fore i j hv hn hw
  back i j := hq.back i j hv hn hw
  turn i j := hq.turn i j hv hn hw
  first d e := hq.first d e hv hn hw
  scale k := hq.scale k hv hn hw
  front d := hq.front d hv hn hw
  echo t i j := hq.echo t i j hv hn hw
  all i j := hq.all i j hv hn hw

#print axioms Converges.limit
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
