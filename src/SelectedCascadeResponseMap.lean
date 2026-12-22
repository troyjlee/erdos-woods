import SelectedCascadeScatter
/-! Solving the linear feedback and propagating the symmetric disk. -/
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

namespace Gate
variable (G : Gate D)

def back (Z : Matrix D D ℂ) := (1 + Z * G.C)⁻¹

def response (Z : Matrix D D ℂ) := G.back Z * Z

def sigma (Z : Matrix D D ℂ) := G.F + G.T * G.response Z * G.Tᵀ

variable {Z : Matrix D D ℂ}

theorem short (h : Strict Z) : ‖Z * G.C‖ < 1 :=
  (norm_mul_le ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) h.op.le).trans_lt G.strict.op)

theorem good (h : Strict Z) : IsUnit (1 + Z * G.C).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  simpa using isUnit_one_sub_of_norm_lt_one
    (show ‖-(Z * G.C)‖ < 1 by rw [norm_neg]; exact G.short h)

theorem forward (h : Strict Z) :
    (1 + Z * G.C) * G.back Z = 1 := mul_nonsing_inv _ (G.good h)

theorem backward (h : Strict Z) :
    G.back Z * (1 + Z * G.C) = 1 := nonsing_inv_mul _ (G.good h)

theorem solve (h : Strict Z) (x : D → ℂ) :
    G.back Z *ᵥ x + Z *ᵥ G.C *ᵥ G.back Z *ᵥ x = x := by
  have hs := congrArg (· *ᵥ x) (G.forward h)
  simpa only [← mulVec_mulVec,add_mulVec,one_mulVec] using hs

theorem undo (h : Strict Z) (x : D → ℂ) :
    G.back Z *ᵥ (x + Z *ᵥ G.C *ᵥ x) = x := by
  have hs := congrArg (· *ᵥ x) (G.backward h)
  simpa only [← mulVec_mulVec,add_mulVec,one_mulVec] using hs

theorem response_symm (h : Strict Z) (hs : Zᵀ = Z) : (G.response Z)ᵀ = G.response Z := by
  have hb := congrArg Matrix.transpose (G.backward h)
  rw [transpose_mul,transpose_one,transpose_add,transpose_mul,transpose_one,G.symm,hs] at hb

  rw [response,transpose_mul,hs]
  calc
    _ = G.back Z * (1+Z * G.C) * Z * (G.back Z)ᵀ := by rw [G.backward h,one_mul]
    _ = G.back Z * Z * ((1+G.C * Z) * (G.back Z)ᵀ) := by
      simp only [Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_add,one_mul,mul_one]
    _ = _ := by rw [hb,mul_one]

theorem sigma_symm (h : Strict Z) (hs : Zᵀ = Z) : (G.sigma Z)ᵀ = G.sigma Z := by
  rw [sigma,transpose_add,G.F_symm,transpose_mul,transpose_mul,transpose_transpose,
    G.response_symm h hs,Matrix.mul_assoc]

theorem sigma_apply (Z) (x) :
    (G.sigma Z) *ᵥ x = G.T *ᵥ G.back Z *ᵥ Z *ᵥ G.Tᵀ *ᵥ x + G.F *ᵥ x := by
  simp only [sigma,response,← mulVec_mulVec,add_mulVec,add_comm]

#print axioms sigma_symm
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
