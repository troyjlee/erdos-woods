import SpectralGraphPivots
import SpectralJetMatch

/-!
# One fixed family of triangular jet bases for the four-term graph
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)
open Filtration.Lift
open ErdosWoods.Comparison.Orders.Metric (predecessors stack)
variable {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')

open ErdosWoods.Comparison.Orders.Metric (PivotBasis rowOrder pivot_basis mem_earlier)

theorem graph_bases :
    letI := rowOrder P.Packets P.Dimensions
    ∃ (e : Board E F → P.Internal) (D : Board E F → Matrix P.Full P.Full (𝓞 E)),
      ∀ x, PivotBasis (stack Z₀.Y 1) (P.fullOrder x) (P.reassign x (e x)) (D x) := by
  let ord := rowOrder P.Packets P.Dimensions
  obtain ⟨e,he⟩ := P.graph_pivots Z₀
  obtain ⟨G,hG⟩ := he.exists
  have ht (x : Board E F) : ∃ D,
      PivotBasis (stack Z₀.Y 1) (P.fullOrder x) (P.reassign x (e x)) D := by
    apply pivot_basis
    intro i hi
    obtain ⟨z,d,hd,_,hz,hk⟩ := hG x i hi
    refine ⟨z,d,hd,fun j hj => hz j ?_,hk⟩
    exact mt mem_earlier.mp hj
  choose D hD using ht
  exact ⟨e,D,hD⟩

#print axioms graph_bases

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
