import SpectralExactDeduction

/-!
# The priority order on graph rows respects antitone block depths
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

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

open ErdosWoods.Comparison.Orders.Symmetric (normalizedRho normalized_perp pivotSq pivotSq_pos
  upperRows rho_det_one)
open ErdosWoods.Comparison.Orders.Metric (insertBlock insertBlock_map insertBlock_mul
  insertBlock_det insertBlock_one predictionMatrix mapped perp gs)
variable (U : Pairing (𝓞 E)) (σ : E →+* ℂ)


open ErdosWoods.Comparison.Orders.Metric (predecessors prior rowOrder stack weighted scales
  balance forward load)
variable (Z₀ : P.Rigged P.packetLog) (t₀ : Index P.plan.process.grade → ℝ)
  (d₀ : ℝ) (e : Board E F → P.Internal)
open ErdosWoods.Comparison.Orders.Metric (Opposite PivotBasis)

theorem antitone_rows {g : P.ColumnsOf → ℝ}
    (ht : ∀ i, g i ≤ d₀)
    (hs : ∀ i j, i ∈ prior P.Dimensions j → g j ≤ g i) :
    letI := rowOrder P.Packets P.Dimensions
    Antitone (Sum.elim (fun _ : P.Packets => d₀) g) := by
  let ord := rowOrder P.Packets P.Dimensions
  intro a b hab
  rcases hab.eq_or_lt with rfl|hl
  · exact le_rfl
  rcases a with a|a <;> rcases b with b|b
  · exact le_rfl
  · exact ht b
  · exact (hl.not_gt (Metric.mem_earlier.mp ((Metric.after_all _ _ a).all b))).elim
  · exact hs a b (((Metric.after_all _ _ b).rows a).mp (Metric.mem_earlier.mpr hl))

theorem ordinary_order (ht : ∀ i, t₀ i ≤ d₀) (hs : Antitone t₀) :
    letI := rowOrder P.Packets P.Dimensions
    Antitone (P.fullDepth t₀ d₀) := by
  apply P.antitone_rows d₀ (fun i => ht i.1)
  intro i j hij
  apply hs
  rcases (Metric.prior_iff _ _ _).mp hij with h|h
  · exact h.le
  exact h.1.le

#print axioms ordinary_order

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
