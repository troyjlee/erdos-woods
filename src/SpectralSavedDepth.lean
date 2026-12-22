import SpectralMixedPredictor
import SpectralShiftTotal

/-!
# Compute the actual neutral depth offsets of every output block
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

def savedDepth (j : Index P.plan.process.grade) :=
  (P.sheets hu j).gain (P.Dimensions j)

theorem saved_nonneg (j : Index P.plan.process.grade) : 0 ≤ P.savedDepth hu j := by
  have hm (Y : Sheet E F.Label) (q : F.Label → ℕ) : 0 ≤ Y.mass q :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Y.band i).width_pos.le
  rw [savedDepth,Sheet.gain]
  exact add_nonneg (div_nonneg (hm _ _) (by norm_num))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hm _ _) (by norm_num)))

theorem saved_main (h : F.Enough (V.trace F)) :
    P.savedDepth hu (Index.main P.plan.process.grade) =
      ((2*m:ℕ):ℝ) * F.average (fun I => (V.trace F I:ℝ)) := by
  have he (a : F.Label) :
      (F.offset (V.trace F) (2*m) a:ℝ) + m * (F.main a:ℝ) =
      ((2*m:ℕ):ℝ) * V.trace F a.2 := by
    exact_mod_cast (by simpa using F.offset_add h (2*m) a :
      F.offset (V.trace F) (2*m) a + m*F.main a = (2*m)*V.trace F a.2)
  change (r.sheet F (V.trace F) (2*m) hu).gain (2*m) = _
  simp only [Sheet.gain,Sheet.mass,sheet,Layout.Label,Fintype.sum_prod_type,Fintype.sum_bool,
    Layout.average,add_div,Finset.sum_div,mul_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h₀ := he (false,i)
  have h₁ := he (true,i)
  simp only [Nat.cast_ofNat,Nat.cast_mul] at *
  linear_combination i.val.width/2 * h₀ + i.val.width/2 * h₁

theorem saved_scalar (l : P.plan.Out) :
    P.savedDepth hu (Index.scalar P.plan.process.grade l) * Module.finrank ℚ E =
      boardMass F (Function.curry (P.residual l)) := by
  rw [P.scalar_mass,field_size,mul_comm]
  rfl

theorem saved_mass (h : F.Enough (V.trace F)) :
    (∑ a : P.ColumnsOf, P.savedDepth hu a.1 * Module.finrank ℚ E) = P.inputMass := by
  rw [P.col_sum,inputMass,P.mass]
  have he : ∀ l, P.savedDepth hu (P.scalarCol l).1 * Module.finrank ℚ E =
      boardMass F (fun g I => P.plan.output (g,I) l) := P.saved_scalar hu
  have hi (i : Rows (2*m)) : P.savedDepth hu (P.mainCol i).1 =
      ((2*m:ℕ):ℝ) * F.average (fun I => (V.trace F I:ℝ)) := P.saved_main hu h
  simp_rw [he,hi]
  simp only [add_left_inj,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    boardLoss,Symmetric.rank,field_size,Nat.cast_add,Nat.cast_one]
  ring

#print axioms saved_mass

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
