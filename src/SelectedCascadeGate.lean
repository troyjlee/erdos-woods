import SelectedCascadeJacobiNorm
/-! The scattering identities for a real squeeze. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

structure Gate (D : Type) [Fintype D] where
  T : Matrix D D ℂ
  C : Matrix D D ℂ
  symm : Cᵀ = C
  realT : Tᴴ = Tᵀ
  realC : Cᴴ = C
  iso : IsUnit T
  schur : Tᵀ * T + C * C = 1

namespace Gate
variable (G : Gate D)

def F := G.T * G.C * G.T⁻¹

theorem det : IsUnit G.T.det := G.T.isUnit_iff_isUnit_det.mp G.iso

theorem left : G.F * G.T = G.T * G.C := by
  rw [F,Matrix.mul_assoc,nonsing_inv_mul _ G.det,mul_one]

theorem post {A B : Matrix D D ℂ} (h : A * G.T = B * G.T) : A = B := by
  have h' := congrArg (· * G.T⁻¹) h
  simpa only [Matrix.mul_assoc,mul_nonsing_inv _ G.det,mul_one] using h'

theorem right : G.Tᵀ * G.F = G.C * G.Tᵀ := by
  apply G.post
  rw [Matrix.mul_assoc,G.left,← Matrix.mul_assoc,Matrix.mul_assoc G.C,
    eq_sub_of_add_eq G.schur]
  noncomm_ring

theorem F_symm : G.Fᵀ = G.F := by
  apply G.post
  rw [G.left]
  simpa only [transpose_mul,transpose_transpose,G.symm] using congrArg Matrix.transpose G.right

theorem F_real : G.Fᴴ = G.F := by
  apply G.post
  rw [G.left]
  simpa only [← G.realT,conjTranspose_mul,conjTranspose_conjTranspose,G.realC] using
    congrArg Matrix.conjTranspose G.right

theorem flip_schur : G.T * G.Tᵀ + G.F * G.F = 1 := by
  apply G.post
  rw [Matrix.add_mul,one_mul,Matrix.mul_assoc,Matrix.mul_assoc,G.left,
    ← Matrix.mul_assoc G.F,G.left,Matrix.mul_assoc,← Matrix.mul_add,G.schur,mul_one]

#print axioms flip_schur
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
