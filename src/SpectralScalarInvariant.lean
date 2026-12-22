import SpectralPrediction
import SpectralEarlierBlock
import SpectralStackTotal

/-!
# The scalar predictions do not change when the main basis changes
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

theorem main_before_scalar (l : P.plan.Out) (i k : Rows (2*m)) :
    P.mainCol i ∈ Metric.prior P.Dimensions (P.scalarCol l) →
      P.mainCol k ∈ Metric.prior P.Dimensions (P.scalarCol l) := by
  rw [Metric.prior_iff,Metric.prior_iff]
  have hn : (P.mainCol i).1 ≠ (P.scalarCol l).1 := by
    exact (show (none : Option P.plan.Out) ≠ some l by simp)
  exact fun h => Or.inl (h.resolve_right fun he => hn he.1)

omit [NumberField E] [IsGalois ℚ E] in
theorem chart_unit (h : U.det = 1) :
    IsUnit (rho (2*m) ((asField U).map σ)).det := by
  have he : ((asField U).map σ).det = 1 := by
    change (σ.mapMatrix _).det = _
    rw [←RingHom.map_det,asField_det U h,map_one]
  rw [rho_det_one _ he]
  exact isUnit_one

theorem scalar_le_equiv (h : U.det = 1) (l : P.plan.Out) {w : ℝ} (hw : 0 ≤ w) :
    ‖perp (P.readings U σ Z₀) (predecessors P.Packets P.Dimensions) (.inr (P.scalarCol l))‖ ≤ w ↔
    ‖perp (P.readings 1 σ Z₀) (predecessors P.Packets P.Dimensions) (.inr (P.scalarCol l))‖ ≤ w := by
  have hc := Metric.after_all P.Packets P.Dimensions (P.scalarCol l)
  unfold readings predictionMatrix
  rw [Metric.after_iff _ _ _ _ hc hw,Metric.after_iff _ _ _ _ hc hw,P.mapped_basis,P.mapped_basis]
  refine forall_congr' fun z => ?_
  have he := Metric.earlier_equiv P.permutation (chart_unit (m:=m) U σ h)
    (chart_unit (m:=m) 1 σ Matrix.det_one) (P.main_before_scalar l) z
  rw [he,scalarCol,Metric.insertBlock_right,Metric.insertBlock_right]

theorem scalar_invariant (h : U.det = 1) (l : P.plan.Out) :
    P.errLog U σ Z₀ (.inr (P.scalarCol l)) = P.errLog 1 σ Z₀ (.inr (P.scalarCol l)) := by
  unfold errLog gs
  exact congrArg log (le_antisymm ((P.scalar_le_equiv U σ Z₀ h l (norm_nonneg _)).mpr le_rfl)
    ((P.scalar_le_equiv U σ Z₀ h l (norm_nonneg _)).mp le_rfl))

theorem difference_invariant (a : P.Packets) :
    P.errLog U σ Z₀ (.inl a) = P.errLog 1 σ Z₀ (.inl a) :=
  Metric.difference_pivot P.Dimensions Z₀.Y (balance b') (P.basisMatrix U) (P.basisMatrix 1) σ a

theorem main_invariant (h : U.det = 1) :
    ∑ i, P.errLog U σ Z₀ (.inr (P.mainCol i)) =
      ∑ i, P.errLog 1 σ Z₀ (.inr (P.mainCol i)) := by
  have ht : ∑ a, P.errLog U σ Z₀ (.inr a) = ∑ a, P.errLog 1 σ Z₀ (.inr a) :=
    Metric.output_total P.Dimensions Z₀.Y (balance b') (P.basisMatrix U) (P.basisMatrix 1) σ
      (P.basis_det U h) (P.basis_det 1 Matrix.det_one)
  have he (M) :
      ∑ a, P.errLog M σ Z₀ (.inr a) = ∑ i, P.errLog M σ Z₀ (.inr (P.mainCol i)) +
        ∑ l, P.errLog M σ Z₀ (.inr (P.scalarCol l)) := by
    rw [← Equiv.sum_comp P.permutation.symm,Fintype.sum_sum_type]
    rfl
  rw [he,he] at ht
  simp_rw [P.scalar_invariant U σ Z₀ h] at ht
  exact add_right_cancel ht

#print axioms main_invariant

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
