import SpectralPriority
import SpectralPacketSupply

/-!
# The two exact output costs and the corresponding integral predictions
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

def mainCol (i : Rows (2*m)) : P.ColumnsOf := P.permutation.symm (.inl i)
def scalarCol (l : P.plan.Out) : P.ColumnsOf := P.permutation.symm (.inr l)

def readings := Metric.predictionMatrix Z₀ (P.basisMatrix U) σ
def errLog (a : P.Packets ⊕ P.ColumnsOf) := gs (P.readings U σ Z₀)
  (predecessors P.Packets P.Dimensions) a

theorem main_precedes (i k : Rows (2*m)) :
    P.mainCol k ∈ prior P.Dimensions (P.mainCol i) ↔ k ∈ upperRows (2*m) i :=
  Metric.same_block P.Dimensions (Index.main P.plan.process.grade) k i

theorem scalar_self (l : P.plan.Out) :
    P.scalarCol l ∉ prior P.Dimensions (P.scalarCol l) := by simp [Metric.prior]

theorem ideal_main (h : U.det = 1) (i : Rows (2*m)) :
    ‖perp (P.idealMatrix U σ) (prior P.Dimensions) (P.mainCol i)‖ =
      √(pivotSq (2*m) (chart r.z σ (asField U)) i) :=
  (Metric.main_perp P.permutation _ i (P.main_precedes i)).trans
    (normalized_perp _ _ (asField_chart (r:=r) U σ h) i)

theorem ideal_scalar (l : P.plan.Out) :
    ‖perp (P.idealMatrix U σ) (prior P.Dimensions) (P.scalarCol l)‖ = 1 :=
  Metric.scalar_perp P.permutation _ l (P.scalar_self l)

theorem main_cost (h : U.det = 1) (i : Rows (2*m)) :
    |P.errLog U σ Z₀ (.inr (P.mainCol i)) + Z₀.H -
      log (√(pivotSq (2*m) (chart r.z σ (asField U)) i))| ≤ 1 := by
  have hp := P.ideal_main U σ h i
  have hh := Z₀.prediction_error (P.basisMatrix U) σ
    (Metric.after_all P.Packets P.Dimensions (P.mainCol i)) (P.target_det σ)
    (P.ideal_eq U σ) (by rw [hp]; exact sqrt_pos.mpr (pivotSq_pos _ _ (asField_chart (r:=r) U σ h) _))
  unfold gs at hh
  rw [hp] at hh
  exact hh

theorem scalar_cost (l : P.plan.Out) :
    |P.errLog U σ Z₀ (.inr (P.scalarCol l)) + Z₀.H| ≤ 1 := by
  have hp := P.ideal_scalar U σ l
  have hh := Z₀.prediction_error (P.basisMatrix U) σ
    (Metric.after_all P.Packets P.Dimensions (P.scalarCol l)) (P.target_det σ)
    (P.ideal_eq U σ) (by rw [hp];exact zero_lt_one)
  unfold gs at hh
  rw [hp,log_one,sub_zero] at hh
  exact hh

#print axioms main_cost
#print axioms scalar_cost

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
