import SelectedCascadeByPoly
/-! Polynomial approximation for each entry of a contractive transfer inverse. -/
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
open Filter Topology MvPolynomial
namespace Approx
variable {I R : Type} [CommRing R] {c : R →+* ℂ} {Ω : (I → ℂ) → Prop}

section
variable [DecidableEq D]

theorem neumann (f : (I → ℂ) → Matrix D D ℂ)
    (ha : ∀ i j, ByPoly c Ω (fun x => f x i j))
    (hn : ∀ x, Ω x → ‖f x‖ < 1) (i j : D) :
    ByPoly c Ω (fun x => (1-f x)⁻¹ i j) := by
  choose p hp using ha
  let M (n : ℕ) := Matrix.of (fun i j => p i j n)
  refine ⟨fun n => (∑ k ∈ range n, M n ^ k) i j,?_⟩
  intro n v x hx ht hv
  let w (k : ℕ) := (eval₂Hom c (v k)).mapMatrix (M (n k))
  have h : Tendsto w atTop (𝓝 (f x)) := by
    exact tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (fun b => hp a b hx ht hv))
  have e : ∀ k, (∑ d ∈ range (n k), w k ^ d) =
      (eval₂Hom c (v k)).mapMatrix (∑ d ∈ range (n k), M (n k) ^ d) := by
    intro k
    simp only [map_sum,map_pow,w]
  have result := sum_inverse ht h (hn x hx)
  simp only [e] at result
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp result i) j
end

#print axioms neumann
end Approx
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
