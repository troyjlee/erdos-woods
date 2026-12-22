import SpectralTiltCharge
import SpectralPanel

/-!
# Log price of the weighted flag test relative to the ordinary test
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

def ordinary (a : P.ColumnsOf) := t₀ a.1

def extraShift (a : P.ColumnsOf) :=
  ((P.sheets hu a.1).flag (P.Dimensions a.1) v).weight a.2

def changed (a : P.ColumnsOf) := P.ordinary t₀ a + P.extraShift v hu a

def predictor (d₀ : ℝ) (h : P.ColumnsOf → ℝ) :=
  (∑ i, d₀ * (w + P.gamma U Z₀ (.inl i))) +
  ∑ k, h k * (w + P.gamma U Z₀ (.inr k))

theorem col_sum (f : P.ColumnsOf → ℝ) :
    ∑ k, f k = ∑ i, f (P.mainCol i) + ∑ l, f (P.scalarCol l) := by
  rw [← Equiv.sum_comp P.permutation.symm,Fintype.sum_sum_type]
  rfl

theorem ordinary_invariant (h : U.det = 1) (d₀ : ℝ) :
    P.predictor U Z₀ w d₀ (P.ordinary t₀) = P.predictor 1 Z₀ w d₀ (P.ordinary t₀) := by
  unfold predictor
  simp_rw [P.gamma_difference U Z₀,P.col_sum,P.gamma_fixed U Z₀ h]
  have h₀ (i : Rows (2*m)) :
      P.ordinary t₀ (P.mainCol i) = t₀ (Index.main P.plan.process.grade) := rfl
  simp_rw [h₀,← mul_sum,sum_add_distrib,P.gamma_total U Z₀ h]

theorem mixed_estimate (d₀ : ℝ) :
    let a := u * flagRate (Row.ratio y j) v.resPrime.val / 2
    P.predictor (r.integralFrame v).direct Z₀ w d₀ (P.changed v t₀ hu) -
        P.predictor 1 Z₀ w d₀ (P.ordinary t₀) ≤
      (Module.finrank ℚ E:ℝ) * J (2*m) * a * log 2 +
      Symmetric.rank (2*m) * ((2*m:ℕ):ℝ) * a * Module.finrank ℚ E := by
  rw [← P.ordinary_invariant (r.integralFrame v).direct Z₀ t₀ w
    (FlagBasis.det_direct _) d₀]
  simp only [predictor,changed,add_mul,sum_add_distrib]
  rw [add_sub_add_left_eq_sub,add_sub_cancel_left,P.col_sum]
  have eh (l : P.plan.Out) : P.extraShift v hu (P.scalarCol l) = 0 := by
    exact mul_zero _
  simp only [eh,zero_mul,sum_const_zero,add_zero]
  exact P.tilted Z₀ v (div_nonneg (mul_nonneg hu
    (flagRate_nonneg _ v.resPrime.property)) (by norm_num)) w

#print axioms mixed_estimate

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
