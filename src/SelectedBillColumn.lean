import SelectedBillSegments

/-!
# Counting the two orders of each pair exactly once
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


open ErdosWoods.Comparison.Four.Spectral.Infinity

theorem column_nodup (s : Size) (b : Bool) : (column s (power b)).Nodup := by
  have h := column_check s (pow_mem b)
  refine List.Pairwise.imp_of_mem (R:=fun I J : Segment => I.B ≤ J.A) ?_ h.1
  rintro I J hi _ e rfl
  exact (h.2 I hi).2.1.not_ge e

def listCost (s : Size) (b : Bool) (u : ℝ) :=
    ∑ I ∈ (column s (power b)).toFinset, ∑ J ∈ (column s (power b)).toFinset, pairFee u I J

theorem pair_charge (s : Size) (b : Bool) {I J : Segment}
    (hi : I ∈ column s (power b)) (hj : J ∈ column s (power b)) :
    pairFee 1 I J = (if J = I then 2*Infinity.diagonal I else 0) +
      (interaction I J + interaction J I) := by
  have h := column_check s (pow_mem b)
  have he : I=J ∨ I.B ≤ J.A ∨ J.B ≤ I.A :=
    List.Pairwise.forall_of_forall_of_flip
      (R:=fun I J : Segment => I=J ∨ I.B ≤ J.A ∨ J.B ≤ I.A)
      (fun _ _ => .inl rfl) (h.1.imp (fun w => .inr (.inl w)))
      (h.1.imp (fun w => .inr (.inr w))) hi hj
  by_cases hh : J=I
  · subst J
    rw [ite_eq_left rfl]
    exact pair_self (h.2 _ hi)
  rw [ite_eq_right hh,zero_add]
  rcases he.resolve_left (Ne.symm hh) with e|e
  · rw [pair_comm,pair_lower (h.2 _ hj) (h.2 _ hi) e,add_comm]
  exact pair_lower (h.2 _ hi) (h.2 _ hj) e

theorem list_fee (s : Size) (b : Bool) :
    listCost s b 1 = 2 * Infinity.fee (column s (power b)) := by
  let L := column s (power b)
  have h (I : Segment) (hi : I ∈ L.toFinset) :
      (∑ J ∈ L.toFinset, pairFee 1 I J) =
        2*Infinity.diagonal I + ((∑ J ∈ L.toFinset, interaction I J) +
          ∑ J ∈ L.toFinset, interaction J I) := by
    simp only [← sum_add_distrib]
    rw [← show (∑ J ∈ L.toFinset, if J=I then 2*Infinity.diagonal I else 0) =
      2*Infinity.diagonal I by simp [hi],← sum_add_distrib]
    exact sum_congr rfl fun J hj =>
      pair_charge s b (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have he : Infinity.fee L = ∑ I ∈ L.toFinset, (Infinity.diagonal I +
      ∑ J ∈ L.toFinset, interaction I J) := by
    unfold Infinity.fee
    rw [← List.sum_toFinset _ (column_nodup s b)]
    exact sum_congr rfl fun I _ => congrArg (_ + ·) (List.sum_toFinset _ (column_nodup s b)).symm
  change (∑ I ∈ L.toFinset, ∑ J ∈ L.toFinset, pairFee 1 I J) = 2*Infinity.fee L
  rw [sum_congr rfl h,he]
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_comm (f:=fun I J => interaction J I)]
  ring

#print axioms list_fee
end Charges
end ErdosWoods.Comparison.Orders.Radicals
