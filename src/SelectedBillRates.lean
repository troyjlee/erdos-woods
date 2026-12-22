import SelectedBillColumn

/-!
# The class of an occupied mark is its table index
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


variable {b : Bool} {I J : Segment}

theorem cell_mark (hi : I ∈ column s (power b)) (i : F.Piece)
    (h : cell I (sample i) ≠ 0) : F.mark (b,i) = some ⟨power b,I.index⟩ := by
  obtain ⟨x,hx,hk,hI⟩ := column_mem.mp hi
  have hz : (sample i:ℝ) ∈ Set.Ico (x.a:ℝ) x.b := by
    by_contra hz
    have he := partition_order s x (sample i)
    rw [ite_eq_right hz] at he
    have hle : cell I (sample i) ≤ ((s.partition x).map fun J => cell J (sample i)).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hI)
    exact h (Nat.eq_zero_of_le_zero (hle.trans he.le))
  have hi : I.index = x.i := by
    unfold Size.partition at hI
    split at hI
    next he =>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hI
      rcases hI with rfl|rfl|rfl <;> exact he.2.symm
    next => obtain rfl := List.mem_singleton.mp hI; rfl
  rw [Layout.mark,← hk,hi]
  exact lookup_some.mpr ⟨hx,hk,hz⟩

theorem index_eq (hi : I ∈ column s (power b)) (hj : J ∈ column s (power b))
    (i j : F.Piece) (ei : cell I (sample i) ≠ 0) (ej : cell J (sample j) ≠ 0) :
    code F (b,i) = code F (b,j) ↔ I.index = J.index := by
  rw [← forget_inj.eq_iff,decode,decode,cell_mark F hi i ei,cell_mark F hj j ej]
  simp

theorem by_column (b : Bool) (i : F.Piece) :
    (F.main (b,i):ℝ) = ∑ I ∈ (column s (power b)).toFinset, (cell I (sample i):ℝ) := by
  rw [Layout.main,order_real,List.sum_toFinset _ (column_nodup s b)]

def link (b : Bool) (u : ℝ) (i j : F.Piece) :=
  (F.main (b,i):ℝ) * F.main (b,j) *
    ((if code F (b,i) = code F (b,j) then u else -1) * shell F directAt i j - shell F reflectAt i j)

def entry (u : ℝ) (i j : F.Piece) (I J : Segment) :=
  (cell I (sample i):ℝ) * cell J (sample j) *
    (same u I J * shell F directAt i j - shell F reflectAt i j)

theorem summed_link (b : Bool) (u : ℝ) (i j : F.Piece) :
    link F b u i j =
      ∑ I ∈ (column s (power b)).toFinset, ∑ J ∈ (column s (power b)).toFinset, entry F u i j I J := by
  rw [link,by_column,by_column,sum_mul,sum_mul]
  refine sum_congr rfl fun I hi => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun J hj => ?_
  rw [entry,same]
  by_cases hh : cell I (sample i) = 0
  · simp [hh]
  by_cases hh' : cell J (sample j) = 0
  · simp [hh']
  simp only [index_eq F (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) _ _ hh hh']

theorem column_total (b : Bool) (u : ℝ) :
    (∑ i, ∑ j, link F b u i j) = listCost s b u := by
  simp_rw [summed_link]
  simp_rw [sum_comm (s:=univ) (t:=(column s (power b)).toFinset)]
  refine sum_congr rfl fun I hi => sum_congr rfl fun J hj => ?_
  have hI := List.mem_toFinset.mp hi
  have hJ := List.mem_toFinset.mp hj
  simp only [entry,mul_sub,mul_left_comm _ (same u I J),sum_sub_distrib,← mul_sum,
    cell_hull F hI hJ,pairFee]

#print axioms column_total
end Charges
end ErdosWoods.Comparison.Orders.Radicals
