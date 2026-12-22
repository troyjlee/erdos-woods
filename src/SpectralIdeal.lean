import SpectralRigged
import SpectralSymmetricPivot
import SpectralInsertMap
import SpectralSpecial

/-!
# Exact output metrics in the filtration coordinates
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
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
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
variable {c : Board E F → Board E F → ℝ}
  (P : V.Presentation r F c n p)

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

open ErdosWoods.Comparison.Orders.Symmetric (normalizedRho normalized_perp pivotSq pivotSq_pos
  upperRows rho_det_one)
open ErdosWoods.Comparison.Orders.Metric (insertBlock insertBlock_map insertBlock_mul
  insertBlock_det insertBlock_one predictionMatrix mapped perp gs)
variable (U : Pairing (𝓞 E)) (σ : E →+* ℂ)

abbrev permutation : P.ColumnsOf ≃ Rows (2*m) ⊕ P.plan.Out :=
  Index.co P.plan.process.grade (2*m)

def basisMatrix : Matrix P.ColumnsOf P.ColumnsOf (𝓞 E) :=
  insertBlock P.permutation (rho (2*m) U)

def asField (U : Pairing (𝓞 E)) : Pairing E := U.map (algebraMap (𝓞 E) E)

def idealMatrix : Matrix P.ColumnsOf P.ColumnsOf ℂ :=
  insertBlock P.permutation (normalizedRho (2*m) (chart r.z σ (asField U)))

omit [NumberField E] in
theorem asField_det (hu : U.det = 1) : (asField U).det = 1 := by
  change ((algebraMap (𝓞 E) E).mapMatrix U).det = 1
  rw [← RingHom.map_det,hu,map_one]

theorem asField_chart (hu : U.det = 1) : (chart r.z σ (asField U)).det ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [r.chart_det,asField_det _ hu,map_one,norm_one]
  exact one_ne_zero

theorem mapped_basis :
    mapped (P.basisMatrix U) σ =
      insertBlock P.permutation (rho (2*m) ((asField U).map σ)) := by
  change ((P.basisMatrix U).map (algebraMap (𝓞 E) E)).map σ = _
  rw [basisMatrix,insertBlock_map,insertBlock_map,rho_map,rho_map]
  rfl

theorem basis_det (hu : U.det = 1) : (P.basisMatrix U).det = 1 := by
  rw [basisMatrix,insertBlock_det]
  apply RingOfIntegers.coe_injective (K:=E)
  rw [map_one,RingHom.map_det]
  exact (congrArg Matrix.det (rho_map (2*m) (algebraMap (𝓞 E) E) U)).trans
    (rho_det_one _ (asField_det _ hu))

theorem basis_identity : P.basisMatrix 1 = 1 := by
  rw [basisMatrix,rho_one,insertBlock_one]

theorem ideal_eq : P.idealMatrix U σ * P.target σ = mapped (P.basisMatrix U) σ := by
  rw [P.mapped_basis]
  change insertBlock P.permutation _ * insertBlock P.permutation (primary r (2*m) σ) = _
  rw [insertBlock_mul]
  congr 1
  have hc : Matrix.diagonal (fun i : Rows (2*m) => (sizeOfRow i:ℂ)⁻¹) *
      Matrix.diagonal (fun i : Rows (2*m) => (sizeOfRow i:ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hh (i : Rows (2*m)) : (sizeOfRow i:ℂ)⁻¹ * (sizeOfRow i:ℂ) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (size_pos i).ne')
    simp only [hh,diagonal_one]
  rw [normalizedRho,primary,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _) _,
    hc,one_mul,chart,rho_mul,Matrix.mul_assoc,rho_cancel,mul_one]

#print axioms ideal_eq

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
