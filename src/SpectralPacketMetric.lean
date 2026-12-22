import SpectralConservation

/-!
# Restoring the packet rows to orthogonal coordinates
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

def mainMatrix : Matrix P.plan.In (Rows (2*m)) E :=
  fun i l => P.matrix i ⟨Index.main P.plan.process.grade,l⟩

def scalarMatrix : Matrix P.plan.In P.plan.Out E :=
  fun i j => P.matrix i ⟨Index.scalar P.plan.process.grade j,0⟩

theorem main_coordinates :
    P.mainMatrix = P.plan.process.supply.L.submatrix id Sum.inl *
      Tuning.coordinates (2*m) (Selected.Q r.z) := by
  ext i l
  change (P.plan.process.supply.L *
    fromBlocks (Tuning.coordinates (2*m) (Selected.Q r.z)) 0 0 (1 : Matrix P.plan.Out P.plan.Out E)) i (.inl l) = _
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

theorem scalar_entry (i : P.plan.In) (j : P.plan.Out) :
    P.scalarMatrix i j = P.plan.process.supply.L i (.inr j) := by
  change (P.plan.process.supply.L *
    fromBlocks (Tuning.coordinates (2*m) (Selected.Q r.z)) 0 0 (1 : Matrix P.plan.Out P.plan.Out E)) i (.inr j) = _
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem restored :
    P.mainMatrix * rho (2*m) (Selected.Q r.z)⁻¹ =
      P.plan.process.supply.L.submatrix id Sum.inl * stretch E (2*m) := by
  have h : IsUnit (Selected.Q r.z).det := by
    rw [Selected.det_Q]
    exact isUnit_iff_ne_zero.mpr r.signed_det
  rw [P.main_coordinates,Tuning.coordinates,Matrix.mul_assoc,Matrix.mul_assoc,
    ← rho_mul,mul_nonsing_inv _ h,rho_one,Matrix.mul_one]

def embedded (σ : E →+* ℂ) :=
  P.mainMatrix.map σ * rho (2*m) (metric r.z σ)

theorem entry (σ : E →+* ℂ) (i : P.plan.In) (l : Rows (2*m)) :
    P.embedded σ i l =
      σ (P.plan.process.supply.L i (.inl l)) * (roundSize l:ℂ) := by
  rw [embedded,metric,← rho_map,← Matrix.map_mul,P.restored,
    Matrix.map_apply,stretch,Matrix.mul_diagonal]
  simp

#print axioms entry
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
