import SpectralReadyDepth
import SpectralSampleAverage
import SpectralTranslatedWeights
import SpectralObservedAdmissible

/-!
# Matrices and weights for all translated packet readings
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

open Tree.Tiling Tree.Tiling.Palette
open ErdosWoods.Comparison.Orders.Metric (prior rowOrder stack Opposite)
open Instructions.OrderedEquality
variable (σ : Gal(E/ℚ)) (D : ℝ)
    (Z₀ : P.Rigged P.packetLog)
    (t₀ : Index P.plan.process.grade → ℝ) (U d₀ : ℝ)
    {u : ℝ} (hu : 0 ≤ u)
    (e : Board E F → P.Internal)

theorem fullScale_one (i : P.Full) : 1 ≤ P.fullScale i := by
  rcases i with (i|i)|i
  · change 1 ≤ exp (P.packetLog i)
    rw [one_le_exp_iff,packetLog]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun l _ =>
      mul_nonneg (Nat.cast_nonneg _) l.val.len_pos.le) (Nat.cast_nonneg _)
  · exact (one_le_exp_iff.mpr le_rfl)
  · exact le_rfl

theorem main_injective : Function.Injective (P.mainLetter σ) := by
  intro i j h
  simpa only [mainLetter,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,true_and] using h

theorem aux_main_injective : Function.Injective (Sum.elim (P.auxLetter σ) (P.mainLetter σ)) := by
  rintro (i|i) (j|j) h <;> simp [auxLetter,mainLetter] at h ⊢ <;> exact h

theorem main_reserve_injective :
    Function.Injective (Sum.elim (P.mainLetter σ) (P.reserveLetter σ)) := by
  rintro (i|i) (j|j) h <;> simp [mainLetter,reserveLetter] at h ⊢ <;> exact h

theorem read_pure :
    letI := rowOrder P.Packets P.Dimensions
    Metric.forward (Opposite.logs (σ • stack Z₀.Y 1) P.fullScale) (P.expenses e)
      (P.fullDepth t₀ U) d₀ =
      P.purePrediction Z₀ t₀ (d₀ / Module.finrank ℚ E) U := by
  let ord := rowOrder P.Packets P.Dimensions
  have he := P.forward_eq Z₀ t₀ U e (d₀ / Module.finrank ℚ E)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')] at he
  rwa [Metric.translated_logs]

theorem read_shifted :
    letI := rowOrder P.Packets P.Dimensions
    ∑ i : P.Full, Tree.Polar.flagDepth (P.localFlags hu v) U t₀ i *
      (d₀ + Opposite.logs (σ • stack Z₀.Y (P.basisMatrix (r.integralFrame v).direct))
        P.fullScale i) = P.mixedPrediction v Z₀ t₀ (d₀ / Module.finrank ℚ E) hu U := by
  let ord := rowOrder P.Packets P.Dimensions
  rw [Metric.translated_logs,mixedPrediction,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),Fintype.sum_sum_type]
  rfl

#print axioms read_pure
#print axioms read_shifted


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
