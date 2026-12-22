import SelectedBillShell

/-!
# A uniform error bound for the added exterior orders
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}


open Charges

theorem width_board :
    (∑ x : Board E F, x.2.val.width) ≤ Fintype.card Gal(E/ℚ) := by
  have hw : (∑ i : F.Piece, i.val.width) ≤ 1 := by
    have h := (Null.Test.layout F).tail 1 zero_lt_one
    have hi (i : F.Piece) : 1 ≤ i.val.lo :=
      F.start.ge.trans (F.cells.under _ i.property i.val.lo_mem).1
    simpa only [hi,ite_true,one_div,inv_one] using h
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) hw

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

theorem slot_tail :
    (∑ y : Board E F, if y ∈ (V.extension r F).core then (0:ℝ)
        else y.2.val.width * (V.extension r F).W y) ≤
      Fintype.card Gal(E/ℚ) * (2*(Z:ℝ)*V.ε) := by
  rw [Fintype.sum_prod_type]
  have h (g : Gal(E/ℚ)) :
      (∑ i : F.Piece, if (g,i) ∈ (V.extension r F).core then (0:ℝ)
        else i.val.width * (V.extension r F).W (g,i)) ≤ 2*(Z:ℝ)*V.ε :=
    V.fits.W_tail (ι:=Rows (2*m)) (r.pointsAt A F) (2*m*C) V.steps V.space
      (fun i => (g,i)) _ (Null.Test.layout F)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun g _ => h g)

variable [IsGalois ℚ E]

theorem one_slot (hf : F.Narrow) (h : 4*A.domain.hi ≤ V.H) (x y : Board E F) :
    (if x ∈ (V.extension r F).core ∧ y ∉ (V.extension r F).core then
        |frequencyCost F x y + frequencyCost F y x| * ((V.extension r F).W y:ℝ) else 0) ≤
      8*A.domain.hi*x.2.val.width * (if y ∈ (V.extension r F).core then (0:ℝ)
        else y.2.val.width*(V.extension r F).W y) := by
  have hp := A.domain.hi_pos
  have hi := x.2.val.width_pos
  have hj := y.2.val.width_pos
  split
  next hh =>
    rw [ite_eq_right hh.2,← mul_assoc]
    by_cases hy : y.2.val.lo ≤ V.H
    · have he : (V.extension r F).W y = 0 :=
        V.fits.W_gap (ι:=Rows (2*m)) (r.pointsAt A F) (2*m*C) V.steps V.space hh.2 hy
      simp [he]
    exact mul_le_mul_of_nonneg_right (Charges.far F hf x y hh.1 (h.trans (not_le.mp hy).le))
      (Nat.cast_nonneg _)
  split <;> positivity

theorem exterior_bound (hf : F.Narrow) (h : 4*A.domain.hi ≤ V.H) :
    Cost.exterior (frequencyCost F) (V.extension r F).core (V.extension r F).W ≤
      8*A.domain.hi*(Fintype.card Gal(E/ℚ):ℝ)^2*(2*Z)*V.ε := by
  have hp := A.domain.hi_pos
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => V.one_slot r F hf h x y).trans ?_
  simp only [← mul_sum,← sum_mul]
  convert mul_le_mul (mul_le_mul_of_nonneg_left (width_board (E:=E) F)
    (show 0 ≤ 8*A.domain.hi by positivity)) (V.slot_tail r F) ?_ (by positivity) using 1
  · ring
  · exact sum_nonneg fun y _ => by have := y.2.val.width_pos;split <;> positivity

#print axioms exterior_bound
end Settings
end ErdosWoods.Comparison.Orders.Radicals
