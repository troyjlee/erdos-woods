import SpectralShiftTotal

/-!
# The mixed predictor has vanishing excess over the ideal flag budget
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

theorem mixed_total (hy : 0 < y) (sub : ErdosWoods.Comparison.Four.Spectral.support y ⊆ B)
    (d₀ : ℝ) :
    ∑ v ∈ points E B, v.place.weight *
        (P.predictor (r.integralFrame v).direct Z₀ w d₀ (P.changed v t₀ hu) -
         P.predictor 1 Z₀ w d₀ (P.ordinary t₀)) ≤
      u * (r.gridFlag (2*m) B + shiftError E y j (2*m)) := by
  rw [← r.total_shift (2*m) hy sub u]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (P.mixed_estimate v Z₀ t₀ w hu d₀) v.place.weight_pos.le

end Presentation
end Settings

omit [IsGalois ℚ E] in
theorem shift_small (E : Type) [Field E] [NumberField E] (y : ℕ) (j : Row)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, shiftError E y j (2*m) ≤ J (2*m) * ε := by
  let v := (Module.finrank ℚ E:ℝ) * fullRate E y j
  obtain ⟨b,hb⟩ := exists_nat_gt (3*v/ε)
  filter_upwards [eventually_ge_atTop b] with m hm
  have hv : 3*v ≤ (((2*m:ℕ):ℝ)+2) * ε := by
    apply (div_le_iff₀ he).mp
    exact hb.le.trans ((Nat.cast_le.mpr (show b ≤ 2*m by omega)).trans (by linarith))
  have h := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ ((2*m:ℕ):ℝ) * (((2*m:ℕ):ℝ) + 1) by positivity)
  unfold shiftError J Symmetric.rank
  unfold v at h
  linarith only [h]

#print axioms shift_small

end ErdosWoods.Comparison.Orders.Radicals
