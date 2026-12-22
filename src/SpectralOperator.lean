import SpectralFrameBounds
import SpectralDeduction

/-!
# A common metric bound for the whole filtration matrix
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

def operatorBound (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) :=
  (copies E s n K m + 1) * (2 * budget E s n K m)

theorem copies_nonneg (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) :
    0 ≤ copies E s n K m := by unfold copies; positivity

theorem input_count : (Fintype.card P.plan.In:ℝ) ≤ copies E s n K m := by
  simp only [copies,Rows,Fintype.card_fin]
  exact_mod_cast P.count

theorem budget_one (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) :
    1 ≤ budget E s n K m := by
  unfold budget Design.ceiling Design.growth Symmetric.rowBound
  have h : (1:ℝ) ≤ 2 := by norm_num
  refine one_le_mul_of_one_le_of_one_le ?_ h
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h)
      (one_le_mul_of_one_le_of_one_le (by have := Nat.cast_nonneg (α:=ℝ) (2*m); linarith)
        (one_le_pow₀ h))))

theorem operator_one (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) :
    1 ≤ operatorBound E s n K m := by
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (copies_nonneg E s n K m))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (budget_one E s n K m))

theorem operator_sq :
    (Fintype.card P.plan.In:ℝ) * (2 * budget E s n K m)^2 ≤
    (operatorBound E s n K m)^2 := by
  rw [operatorBound,mul_pow (copies E s n K m + 1)]
  refine mul_le_mul_of_nonneg_right (P.input_count.trans ?_) (sq_nonneg _)
  nlinarith only [copies_nonneg E s n K m,sq_nonneg (copies E s n K m)]

theorem frame_dual (σ : E →+* ℂ) (z : Rows (2*m) ⊕ P.plan.Out → ℂ) :
    ∑ i, ‖∑ k, P.frameRow σ i k * z k‖^2 ≤
    (operatorBound E s n K m)^2 * (∑ k, ‖z k‖^2) := by
  have h : 0 ≤ ∑ k, ‖z k‖^2 := by positivity
  calc
    _ ≤ ∑ _ : P.plan.In, (2 * budget E s n K m * √(∑ k, ‖z k‖^2))^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (P.row_dual σ i z) 2
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,sq_sqrt h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right P.operator_sq h

#print axioms frame_dual
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
