import SpectralSavedDepth

/-!
# The unweighted predictor drop from all of the neutral offsets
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

def lowered (a : P.ColumnsOf) := P.ordinary t₀ a - P.savedDepth hu a.1

theorem gain_main_lower (h : F.Enough (V.trace F)) :
    boardCorrection F (V.trace F) E (2*m) ≤
      ∑ i, P.savedDepth hu (P.mainCol i).1 * (P.gamma 1 Z₀ (.inr (P.mainCol i)) +
        Module.finrank ℚ E * (Z₀.H+1)) := by
  let k := Index.main P.plan.process.grade
  have he (i : Rows (2*m)) : (P.mainCol i).1 = k := rfl
  have h₀ : (Module.finrank ℚ E:ℝ) * gram (2*m) ≤
      ∑ i, (P.gamma 1 Z₀ (.inr (P.mainCol i)) + Module.finrank ℚ E * (Z₀.H+1)) := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,←mul_assoc,
      Nat.cast_add,Nat.cast_one]
    exact sub_le_iff_le_add.mp (P.gamma_plain Z₀)
  simp_rw [he]
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (P.saved_nonneg hu k))
  rw [boardCorrection,field_size,show k = _ from rfl,P.saved_main hu h]
  exact le_of_eq (by ring)

theorem compensated (h : F.Enough (V.trace F)) :
    boardCorrection F (V.trace F) E (2*m) ≤
      ∑ a : P.ColumnsOf, P.savedDepth hu a.1 * (P.gamma 1 Z₀ (.inr a) +
        Module.finrank ℚ E * (Z₀.H+1)) := by
  rw [P.col_sum]
  refine le_add_of_le_of_nonneg (P.gain_main_lower Z₀ hu h) (sum_nonneg fun l _ =>
    mul_nonneg (P.saved_nonneg hu _) ?_)
  linarith only [(abs_le.mp (P.gamma_scalar 1 Z₀ l)).1]

theorem drop_predictor (h : F.Enough (V.trace F)) (d₀ : ℝ) :
    let e := (Module.finrank ℚ E:ℝ)
    P.predictor 1 Z₀ (e*w) d₀ (P.lowered t₀ hu) -
      P.predictor 1 Z₀ (e*w) d₀ (P.ordinary t₀) ≤
      (Z₀.H+1-w) * P.inputMass - boardCorrection F (V.trace F) E (2*m) := by
  refine le_trans (b:=_ - (∑ a : P.ColumnsOf, P.savedDepth hu a.1 *
    (P.gamma 1 Z₀ (.inr a) + Module.finrank ℚ E * (Z₀.H+1)))) ?_
    (sub_le_sub_left (P.compensated Z₀ hu h) _)
  dsimp only [predictor,lowered]
  rw [add_sub_add_left_eq_sub,← P.saved_mass hu h,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun a _ => by ring)

#print axioms drop_predictor

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
