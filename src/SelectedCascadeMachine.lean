import SelectedCascadeTriangular
/-! A Jacobi gate for every admissible pair of triangular factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

def matC : Matrix D D ℝ →+* Matrix D D ℂ := Complex.ofRealHom.mapMatrix

theorem matC_apply (M : Matrix D D ℝ) (i j) :
    (matC M) i j = (M i j : ℂ) := rfl

theorem matC_transpose (M : Matrix D D ℝ) :
    matC (Mᵀ) = (matC M)ᵀ := rfl

theorem matC_adj (M : Matrix D D ℝ) :
    (matC M)ᴴ = (matC M)ᵀ := by
  ext i j
  simp [matC_apply]

namespace Setup
variable (A : Setup D)

theorem pair :
    (A.L * A.U)ᵀ * (A.L * A.U) + (A.Uᵀ * A.K * A.U) * (A.Uᵀ * A.K * A.U) = 1 := by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.Lᵀ,A.schur]
  conv_rhs => rw [← A.unit]
  noncomm_ring

def gate : Gate D where
  T := matC (A.L * A.U)
  C := matC (A.Uᵀ * A.K * A.U)
  symm := by simp only [← matC_transpose,transpose_mul,transpose_transpose,A.symm,Matrix.mul_assoc]
  realT := matC_adj _
  realC := by
    rw [matC_adj,← matC_transpose]
    simp only [transpose_mul,transpose_transpose,A.symm,Matrix.mul_assoc]
  iso := (A.isoL.mul A.isoU).map matC
  schur := by
    rw [← matC_transpose,← map_mul,← map_mul,← map_add,A.pair,map_one]

theorem gate_T : A.gate.T = matC A.L * matC A.U := map_mul ..

theorem gate_C : A.gate.C = (matC A.U)ᵀ * matC A.K * matC A.U := by
  change matC _ = _
  rw [map_mul,map_mul,matC_transpose]

theorem detU : IsUnit (matC A.U).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (A.isoU.map matC)

def enter (x : D → ℂ) := (matC A.U)⁻¹ *ᵥ x

theorem enter_eq (x : D → ℂ) : matC A.U *ᵥ A.enter x = x := by
  rw [enter,mulVec_mulVec,mul_nonsing_inv _ A.detU,one_mulVec]

theorem emit_eq (x : D → ℂ) : A.gate.T *ᵥ A.enter x = matC A.L *ᵥ x := by
  rw [gate_T,← mulVec_mulVec,enter_eq]

#print axioms gate
end Setup
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
