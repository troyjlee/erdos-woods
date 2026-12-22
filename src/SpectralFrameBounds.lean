import SpectralPacketMetric

/-!
# Embedded packet row bounds in the orthogonal sum metric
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

variable (σ : E →+* ℂ) (i : P.plan.In)

def frameRow : Rows (2*m) ⊕ P.plan.Out → ℂ :=
  Sum.elim (fun l => P.embedded σ i l / (sizeOfRow l:ℂ))
    (fun j => σ (P.scalarMatrix i j))

theorem frame_entry (k : Rows (2*m) ⊕ P.plan.Out) :
    ‖P.frameRow σ i k‖ ≤ 2 * ‖σ (P.plan.process.supply.L i k)‖ := by
  cases k with
  | inl l =>
    simp only [frameRow,Sum.elim_inl,P.entry,norm_div,norm_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_of_nonneg (size_pos l).le]
    rw [div_le_iff₀ (size_pos l),mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (round_le l) (norm_nonneg _)
  | inr j =>
    simp only [frameRow,Sum.elim_inr,P.scalar_entry]
    linarith [norm_nonneg (σ (P.plan.process.supply.L i (.inr j)))]

theorem row_cost :
    (∑ k, ‖P.frameRow σ i k‖) ≤ 2 * budget E s n K m := by
  have h := (P.control σ).rows i
  calc
    _ ≤ ∑ k, 2 * ‖σ (P.plan.process.supply.L i k)‖ :=
      sum_le_sum fun k _ => P.frame_entry σ i k
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem row_squared :
    (∑ k, ‖P.frameRow σ i k‖ ^ 2) =
      rowSq (P.embedded σ i) + ∑ j, ‖σ (P.scalarMatrix i j)‖^2 := by
  rw [Fintype.sum_sum_type,rowSq]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [frameRow,Sum.elim_inl,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (size_pos l).le,div_pow,size_sq]

theorem row_cost_sq :
    rowSq (P.embedded σ i) + (∑ j, ‖σ (P.scalarMatrix i j)‖^2) ≤
      (2 * budget E s n K m)^2 := by
  rw [← P.row_squared]
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (P.row_cost σ i) 2)

theorem row_dual (z : Rows (2*m) ⊕ P.plan.Out → ℂ) :
    ‖∑ k, P.frameRow σ i k * z k‖ ≤
      2 * budget E s n K m * √(∑ k, ‖z k‖^2) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (P.row_cost σ i) (sqrt_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (le_sqrt (norm_nonneg _) (by positivity)).mpr (single_le_sum (f := fun j => ‖z j‖^2)
    (fun j _ => sq_nonneg _) hk)

#print axioms row_cost_sq
#print axioms row_dual
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
