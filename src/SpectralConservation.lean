import SpectralMainBlock
import SelectedNullSplit

/-!
# Conservation of all order moments across the filtration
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
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable {c : Board E F → Board E F → ℝ}
  (P : V.Presentation r F c n p)

omit [IsGalois ℚ E] in
theorem moment (x : Board E F) (u : ℕ → ℝ) :
    (∑ i, u (P.plan.input x i)) =
      (∑ i, u ((V.schedule r F).list m m x i)) + ∑ i, u (P.plan.output x i) := by
  let M := P.plan.process.supply.T x
  have h := Fintype.sum_equiv M.e (fun i => u (P.plan.input x i))
    (fun j => u (Sum.elim ((V.schedule r F).list m m x) (P.plan.output x) j))
    (fun i => congrArg u (M.order i).symm)
  rw [Fintype.sum_sum_type] at h
  exact h

omit [IsGalois ℚ E] in
theorem commute {I : Type} [Fintype I] (a : Board E F → I → ℝ) :
    (∑ i, totalOn F (fun x => a x i)) = totalOn F (fun x => ∑ i, a x i) := by
  rw [totalOn]
  simp only [totalOn, Layout.average,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_comm

omit [IsGalois ℚ E] in
theorem transport (u : ℕ → ℝ) :
    (∑ i, totalOn F (fun x => u (P.plan.input x i))) =
      totalOn F (fun x => ∑ i, u ((V.schedule r F).list m m x i)) +
      ∑ i, totalOn F (fun x => u (P.plan.output x i)) := by
  rw [commute (fun x i => u (P.plan.input x i)),commute (fun x i => u (P.plan.output x i))]
  simp_rw [P.moment _ u]
  rw [totalOn.add]

theorem square (h : F.Follows (V.trace F) L H N f) :
    (∑ i, boardSquare F (fun g I => P.plan.input (g,I) i)) =
      r.gridSquare (2*m) s L H N f +
      ∑ i, boardSquare F (fun g I => P.plan.output (g,I) i) := by
  rw [← V.main_square_total r F h]
  exact P.transport (fun k => (k:ℝ)^2)

omit [IsGalois ℚ E] in
theorem mass :
    (∑ i, boardMass F (fun g I => P.plan.input (g,I) i)) =
      boardLoss F (V.trace F) E (2*m) +
      ∑ i, boardMass F (fun g I => P.plan.output (g,I) i) := by
  rw [← V.main_sum_total r F]
  exact P.transport Nat.cast

#print axioms square
#print axioms mass
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
