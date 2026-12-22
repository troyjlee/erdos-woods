import SpectralGraphBases
import SpectralOppositeBudget
import SpectralPredictorBudget
import SpectralArchCharge

/-!
# Actual column widths and pure depths on the graph alphabet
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

def fullScale : P.Full → ℝ := scales (balance P.packetLog)

theorem fullScale_pos (i : P.Full) : 0 < P.fullScale i :=
  Metric.scales_positive _ i

def fullDepth : P.Full → ℝ := Sum.elim (fun _ => d₀) (P.ordinary t₀)

def lengths (x : Board E F) := x.2.val.len

def expenses : P.Full → ℝ :=
  load P.fullOrder (fun x => P.reassign x (e x)) (lengths (E:=E) (F:=F))

theorem full_logs :
    letI := rowOrder P.Packets P.Dimensions
    Metric.Opposite.logs (stack Z₀.Y 1) P.fullScale = P.gamma 1 Z₀ := by
  have hm : P.basisMatrix 1 = 1 := by
    rw [basisMatrix,rho_one,insertBlock_one]
  funext i
  rw [gamma]
  simp only [errLog,readings,hm]
  rfl

theorem total_scale :
    (Module.finrank ℚ E:ℝ) * (∑ i, log (P.fullScale i)) = ∑ i, P.expenses e i := by
  have hs : (∑ i, log (P.fullScale i)) = ∑ i, P.packetLog i := by
    simp [fullScale,scales,balance,Fintype.sum_sum_type]
  rw [hs,expenses,Metric.load_total]
  simp only [fullOrder,Lift.padding,loadAt,padded,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,Nat.cast_zero,sum_const_zero,add_zero]
  have hn : (Module.finrank ℚ E:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp only [packetLog,boardLength,Layout.logarithmic,←Nat.card_eq_fintype_card (α:=Gal(E/ℚ)),
    IsGalois.card_aut_eq_finrank,Finset.mul_sum,
    mul_div_cancel₀ _ hn,lengths,
    Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_comm];simp [mul_comm]

#print axioms full_logs
#print axioms total_scale

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
