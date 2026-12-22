import SpectralOperator

/-!
# The exact column metric of a presentation

The columns use the order of the filtration. In the coordinates of the
symmetric power the diagonal is the square root of the binomial weight.
All scalar outputs use the identity metric.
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

open scoped ComplexConjugate

abbrev ColumnsOf :=
  Column (Index.degree P.plan.process.grade (2*m))

def primary (r : Radicals (Row.ratio y j).value E) (n : ℕ) (σ : E →+* ℂ) :=
  diagonal (fun i : Rows n => (sizeOfRow i : ℂ)) * (rho n (Selected.Q r.z)).map σ

def polar (σ : E →+* ℂ) : Matrix (Rows (2*m) ⊕ P.plan.Out) (Rows (2*m) ⊕ P.plan.Out) ℂ :=
  fromBlocks (primary r (2*m) σ) 0 0 1

def target (σ : E →+* ℂ) : Matrix P.ColumnsOf P.ColumnsOf ℂ :=
  (P.polar σ).submatrix (Index.co P.plan.process.grade (2*m))
    (Index.co P.plan.process.grade (2*m))

theorem rho_cancel (r : Radicals (Row.ratio y j).value E) (n : ℕ) (σ : E →+* ℂ) :
    rho n (metric r.z σ) * (rho n (Selected.Q r.z)).map σ = 1 := by
  have h : IsUnit (Selected.Q r.z).det := by
    rw [Selected.det_Q]
    exact isUnit_iff_ne_zero.mpr r.signed_det
  rw [metric,←rho_map,←Matrix.map_mul,←rho_mul,nonsing_inv_mul _ h,rho_one,
    Matrix.map_one σ (map_zero _) (map_one _)]

theorem primary_det (r : Radicals (Row.ratio y j).value E) (n : ℕ) (σ : E →+* ℂ) :
    IsUnit (primary r n σ).det := by
  have h := congrArg Matrix.det (rho_cancel r n σ)
  rw [det_mul,det_one] at h
  rw [primary,det_mul,det_diagonal]
  refine IsUnit.mul (isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => ?_))
    (isUnit_of_mul_isUnit_right (isUnit_iff_ne_zero.mpr (by rw [h];exact one_ne_zero)))
  exact_mod_cast (size_pos i).ne'

theorem target_det (σ : E →+* ℂ) : IsUnit (P.target σ).det := by
  rw [target,det_submatrix_equiv_self,polar,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact primary_det r (2*m) σ

theorem target_conj (σ : E →+* ℂ) (a b : P.ColumnsOf) :
    P.target (ComplexEmbedding.conjugate σ) a b = conj (P.target σ a b) := by
  have h (i j : Rows (2*m) ⊕ P.plan.Out) :
      P.polar (ComplexEmbedding.conjugate σ) i j = conj (P.polar σ i j) := by
    cases i <;> cases j <;>
      simp [polar,primary,diagonal_mul,Matrix.one_apply,apply_ite,ComplexEmbedding.conjugate]
  exact h _ _

#print axioms target_det
#print axioms target_conj
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
