import SelectedCascadeMachine
/-! The degree-zero charge equals the prescribed quadratic form. -/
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

namespace Setup
variable (A : Setup D)

def value (x : D → ℂ) :=
  (star x ⬝ᵥ matC A.G *ᵥ x - x ⬝ᵥ matC A.K *ᵥ x).re

theorem full_gram :
    (matC A.U)ᵀ * matC A.G * matC A.U = 1 := by
  rw [← matC_transpose,← map_mul,← map_mul,A.unit,map_one]

theorem norm_enter (x : D → ℂ) :
    star x ⬝ᵥ matC A.G *ᵥ x = star (A.enter x) ⬝ᵥ A.enter x := by
  calc
    _ = star (matC A.U *ᵥ A.enter x) ⬝ᵥ matC A.G *ᵥ matC A.U *ᵥ A.enter x := by
      rw [A.enter_eq]
    _ = _ := by
      rw [adj,matC_adj,mulVec_mulVec,mulVec_mulVec,A.full_gram,one_mulVec]

theorem sym_enter (x : D → ℂ) :
    A.enter x ⬝ᵥ A.gate.C *ᵥ A.enter x = x ⬝ᵥ matC A.K *ᵥ x := by
  rw [A.gate_C,← mulVec_mulVec,A.enter_eq,← mulVec_mulVec,dotProduct_transpose_mulVec,
      A.enter_eq,dotProduct_comm]

def tax (Z : Matrix D D ℂ) (w x : D → ℂ) :=
  increment Z w (A.enter x) - A.gate.charge Z (translate Z w (A.enter x))

theorem tax_zero (x : D → ℂ) : (A.tax 0 0 x).re = A.value x := by
  rw [value,A.norm_enter,← A.sym_enter]
  simp [tax,increment,Gate.charge,translate,Gate.back]

theorem value_eq (x : D → ℂ) :
    A.value x =
    ∑ i, ∑ j, (A.G i j * (conj (x i) * x j).re - A.K i j * (x i * x j).re) := by
  unfold value
  simp only [dotProduct,mulVec,Pi.star_apply,Complex.star_def,matC_apply,
    mul_sum, ← sum_sub_distrib,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,mul_left_comm (x i),Complex.sub_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

end Setup

theorem node_cost {b : D → Band} (g : Gauge b) (x : D → ℂ) :
    ((setup g).tax 0 0 x).re = g.value x :=
  ((setup g).tax_zero x).trans ((setup g).value_eq x)

#print axioms node_cost
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
