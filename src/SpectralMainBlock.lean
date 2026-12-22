import SpectralSquares

/-!
# Power sums of the actual symmetric rows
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

omit [IsGalois ℚ E] in
theorem main_square_eq (x : Board E F) :
    (∑ i : Rows (2*m), ((V.schedule r F).list m m x i:ℝ)^2) =
    Symmetric.rank (2*m) * (↑(2*m:ℕ):ℝ)^2 * (V.trace F x.2:ℝ)^2 +
    J (2*m) / 2 * (F.main (r.cellLabel F x.1 x.2):ℝ)^2 := by
  simp_rw [V.row_eq]
  erw [Fin.sum_univ_eq_sum_range (fun i =>
    (Symmetric.q (2*m) (V.trace F x.2) (F.main (r.cellLabel F x.1 x.2)) i)^2),
    Symmetric.square]
  ring

theorem main_square_total (h : F.Follows (V.trace F) L H N f) :
    totalOn F (fun x => ∑ i : Rows (2*m), ((V.schedule r F).list m m x i:ℝ)^2) =
      r.gridSquare (2*m) s L H N f := by
  simp_rw [V.main_square_eq]
  rw [totalOn.add,totalOn.mul,totalOn.mul,
    totalOn.same F (fun I => (V.trace F I:ℝ)^2),
    follows_square _ _ h,r.primary_square F (V.trace F) h]
  unfold gridSquare traceScale priceScale
  ring

omit [IsGalois ℚ E] in
theorem main_sum_eq (x : Board E F) :
    (∑ i : Rows (2*m), ((V.schedule r F).list m m x i:ℝ)) =
    (↑(2*m:ℕ):ℝ) * Symmetric.rank (2*m) * (V.trace F x.2:ℝ) := by
  simp_rw [V.row_eq]
  erw [Fin.sum_univ_eq_sum_range (fun i =>
    Symmetric.q (2*m) (V.trace F x.2) (F.main (r.cellLabel F x.1 x.2)) i),
    trace_sum]
  ring

omit [IsGalois ℚ E] in
theorem main_sum_total :
    totalOn F (fun x => ∑ i : Rows (2*m), ((V.schedule r F).list m m x i:ℝ)) =
      boardLoss F (V.trace F) E (2*m) := by
  simp_rw [V.main_sum_eq]
  rw [totalOn.mul,totalOn.same F (fun I => (V.trace F I:ℝ))]
  rfl

def boardDet :=
  totalOn F (fun x => archScalar (V.product r F x))

theorem boardDet_le (hy : Row.Ready y s.cut) :
    V.boardDet r F ≤ r.gridHeight F (V.trace F) (2*m) := by
  refine (totalOn.mono F _ _ (V.bound_arch r F)).trans (le_of_eq ?_)
  rw [V.rows_total r F (Row.primitive hy.positive j) (Row.small hy j)]
  unfold gridHeight priceScale
  ring

#print axioms boardDet_le
#print axioms main_square_total
end Settings
end ErdosWoods.Comparison.Orders.Radicals
