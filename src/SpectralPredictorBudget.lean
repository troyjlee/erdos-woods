import SpectralNeutralProduct

/-!
# The pure and mixed predictors with the block pivot deductions included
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

variable {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
open ErdosWoods.Comparison.Orders.Metric (predecessors prior rowOrder stack weighted scales balance)

variable (t₀ : Index P.plan.process.grade → ℝ) (w : ℝ)
  {u : ℝ} (hu : 0 ≤ u)

variable {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

def deducted := ∑ i, t₀ i * P.blockLength i

def purePrediction (d₀ : ℝ) :=
  P.predictor 1 Z₀ ((Module.finrank ℚ E:ℝ) * w) d₀ (P.ordinary t₀) - P.deducted t₀

def mixedPrediction (d₀ : ℝ) :=
  P.predictor (r.integralFrame v).direct Z₀ ((Module.finrank ℚ E:ℝ) * w) d₀
    (P.changed v t₀ hu)

variable (S Q Y)

theorem pure_change (h : F.Enough (V.trace F)) (d₀ : ℝ) :
    P.purePrediction Z₀ (t₀ - P.savedDepth hu) w d₀ - P.purePrediction Z₀ t₀ w d₀ ≤
      -(w * P.inputMass) + (Z₀.H+1)*P.inputMass + boardBase F (V.trace F) E (2*m) -
        boardCorrection F (V.trace F) E (2*m) +
        ∑ i, (frequencyProfile F S Q Y (P.residual i)).product := by
  have he := P.drop_predictor Z₀ t₀ w hu h d₀
  rw [show P.lowered t₀ hu = P.ordinary (t₀ - P.savedDepth hu) from rfl] at he
  have ht : P.deducted (t₀ - P.savedDepth hu) =
      P.deducted t₀ - (boardBase F (V.trace F) E (2*m) +
        ∑ i, (frequencyProfile F S Q Y (P.residual i)).product) := by
    rw [← P.net_product hu S Q Y h]
    simp only [deducted,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [purePrediction,purePrediction,ht]
  linarith only [he]

theorem mixed_change (hy : 0 < y) (sub : ErdosWoods.Comparison.Four.Spectral.support y ⊆ B)
    (d₀ : ℝ) :
    (∑ v ∈ points E B, v.place.weight *
      (P.mixedPrediction v Z₀ t₀ w hu d₀ - P.purePrediction Z₀ t₀ w d₀ - P.deducted t₀)) ≤
      u * (r.gridFlag (2*m) B + shiftError E y j (2*m)) := by
  have e (x y z : ℝ) : x - (y - z) - z = x - y := by ring
  simp only [mixedPrediction,purePrediction,e]
  exact P.mixed_total Z₀ t₀ _ hu hy sub d₀

#print axioms pure_change
#print axioms mixed_change

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
