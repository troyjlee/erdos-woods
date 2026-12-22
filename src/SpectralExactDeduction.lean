import SpectralFullScale

/-!
# Recover the exact pure predictor from the graph reassignment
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

theorem packet_zero (i : P.Packets) : P.expenses e (.inl i) = 0 := by
  simp [expenses,load,P.reassign_packet]

theorem expenses_total (j : Index P.plan.process.grade) :
    ∑ k : Rows (P.Dimensions j), P.expenses e (.inr ⟨j,k⟩) = P.blockLength j := by
  unfold expenses load
  rw [sum_comm]
  simp_rw [←Finset.mul_sum,← Nat.cast_sum, P.reassign_total]
  simp only [blockLength,boardLength,Fintype.sum_prod_type,Layout.logarithmic,
    lengths,Function.curry,mul_comm]

theorem exact_deduction :
    ∑ i, P.fullDepth t₀ d₀ i * P.expenses e i = P.deducted t₀ := by
  simp only [Fintype.sum_sum_type,P.packet_zero,mul_zero,sum_const_zero,zero_add]
  rw [Fintype.sum_sigma,deducted]
  refine sum_congr rfl fun j _ => ?_
  change (∑ k : Rows (P.Dimensions j), t₀ j * P.expenses e (.inr ⟨j,k⟩)) =
    t₀ j * P.blockLength j
  rw [←Finset.mul_sum,P.expenses_total]

theorem forward_eq (w : ℝ) :
    letI := rowOrder P.Packets P.Dimensions
    forward (Metric.Opposite.logs (stack Z₀.Y 1) P.fullScale)
      (P.expenses e) (P.fullDepth t₀ d₀) (Module.finrank ℚ E*w) =
        P.purePrediction Z₀ t₀ w d₀ := by
  rw [P.full_logs Z₀,forward,purePrediction]
  simp only [mul_sub,sum_sub_distrib,P.exact_deduction]
  rw [Fintype.sum_sum_type]
  rfl

#print axioms forward_eq

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
