import SpectralSessionExists
import SpectralPredictorBudget
import SelectedNullLimits

/-!
# From sampled channel lengths to the logarithmic lengths of an arbitrary board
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

variable {q : Ratio}
open Haar (sample Division)

theorem weighted_length (z : Weight F E) (x : ℝ) :
    ((enumerate v F z x).length:ℝ) * x =
      ∑ g, F.ordinary (fun I => (z g I:ℝ)) v.resPrime x * x := by
  rw [enumerate_length,sum_mul]
  refine sum_congr rfl fun g _ => congrArg (· * x) ?_
  simp only [Layout.hits,sum_filter]
  rw [sum_comm,Layout.ordinary]
  rfl

theorem weighted_length_limit (q : Ratio) (z : Weight F E) :
    Tendsto (fun w => (F.refineAt q v w).estimate
      (fun x => ((enumerate v F z x).length:ℝ) * x)) atTop (𝓝 (boardLength F z)) := by
  simp_rw [weighted_length,Division.estimate_sum]
  exact tendsto_finsetSum _ (fun g _ => F.ordinary_limit q v (fun I => (z g I:ℝ)))

theorem priced_length_limit (q : Ratio) (z : Weight F E) (a : ℝ) :
    Tendsto (fun w => (F.refineAt q v w).estimate
      (fun x => ((enumerate v F z x).length:ℝ) * x *
        (a / (1 + Haar.tol w) - ((1 + Haar.tol w) - 1)))) atTop
      (𝓝 (a * boardLength F z)) := by
  have h : Tendsto (fun w => a / (1 + Haar.tol w) - ((1 + Haar.tol w) - 1))
      atTop (𝓝 a) := by
    have hu : Tendsto (fun w => 1 + Haar.tol w) atTop (𝓝 (1:ℝ)) := by
      simpa only [add_zero] using Haar.tol_limit.const_add 1
    simpa using (tendsto_const_nhds (x:=a) |>.div hu one_ne_zero).sub (hu.sub_const 1)
  refine (h.mul (weighted_length_limit v F q z)).congr fun w => ?_
  rw [← Division.estimate_scale]
  exact congrArg _ (funext fun x => mul_comm _ _)

#print axioms priced_length_limit
end ErdosWoods.Comparison.Orders.Radicals
