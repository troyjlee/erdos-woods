import SelectedBillDifference

/-!
# A bound on the Galois board outside the core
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

namespace Charges
open Trace Haar


theorem shell_bound (hf : F.Narrow) (I J : F.Piece) {L : ℝ}
    (hI : I.val.lo < L) (hJ : 4*L ≤ J.val.lo) :
    |shell F directAt I J| + |shell F reflectAt I J| ≤
      (4*L)*I.val.width*J.val.width := by
  have hl := I.val.pos.trans hI
  have h : I.val.hi ≤ 2*L := le_of_not_gt fun h =>
    (by linarith : ¬ 2*L < 2*I.val.lo) (hf I I.val.lo I.val.lo_mem (2*L) ⟨by linarith,h⟩)
  apply kernel_bound (one_div_lt_one_div_of_lt I.val.pos I.val.lt)
    (one_div_lt_one_div_of_lt J.val.pos J.val.lt) (by have := J.val.hi_pos;positivity)
    (by positivity)
  have hx := one_div_le_one_div_of_le I.val.hi_pos h
  have hy := one_div_le_one_div_of_le (show 0 < 4*L by positivity) hJ
  linarith [show 1/(2*L) = 2*(1/(4*L)) by field_simp;ring]

theorem shell_flip (K : ℝ → ℝ → ℝ) (h : ∀ x y, K x y = K y x) (I J : F.Piece) :
    shell F K I J = shell F K J I := by
  unfold shell rect
  rw [h (1/I.val.lo) (1/J.val.lo),h (1/I.val.lo) (1/J.val.hi),
    h (1/I.val.hi) (1/J.val.lo),h (1/I.val.hi) (1/J.val.hi)]
  ring

theorem at_bound (c : Gal(E/ℚ)) (x y : Board E F) :
    |atCost F c x y| ≤ |shell F directAt x.2 y.2| + |shell F reflectAt x.2 y.2| := by
  rw [atCost, abs_neg]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> split <;> simp

variable [IsGalois ℚ E]

theorem frequency_abs (x y : Board E F) :
    |frequencyCost F x y| ≤ |shell F directAt x.2 y.2| + |shell F reflectAt x.2 y.2| := by
  have hp : (0:ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  rw [frequencyCost,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun σ _ => at_bound F (starAuto σ) x y)).trans ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,Embeddings.card,le_refl]

theorem far (hf : F.Narrow) (x y : Board E F) {L : ℝ}
    (hI : x.2.val.lo < L) (hJ : 4*L ≤ y.2.val.lo) :
    |frequencyCost F x y + frequencyCost F y x| ≤
      (8*L)*x.2.val.width*y.2.val.width := by
  have h := frequency_abs F y x
  rw [shell_flip F directAt (fun x y => by rw [directAt,directAt,min_comm,abs_sub_comm]),
    shell_flip F reflectAt (fun x y => by rw [reflectAt,reflectAt,add_comm])] at h
  linarith only [abs_add_le (frequencyCost F x y) (frequencyCost F y x),
    frequency_abs F x y,h,shell_bound F hf _ _ hI hJ]

#print axioms far
end Charges
end ErdosWoods.Comparison.Orders.Radicals
