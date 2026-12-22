import SelectedNullProfile
import SpectralPresentation
import Grid.Comparison.SixInfinity

/-!
# Exact endpoint changes for one marked segment

Independence from all additional cuts follows by finite interpolation.
No regularity is needed of the kernel in this reduction.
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

theorem cell_here (hi : I ∈ column s (power b)) (i : F.Piece)
    {z : ℝ} (hz : z ∈ i.val) : cell I (sample i) = cell I z := by
  have he : (sample i:ℝ) ∈ Set.Ico ((I.A:ℝ)/20) ((I.B:ℝ)/20) ↔
      z ∈ Set.Ico ((I.A:ℝ)/20) ((I.B:ℝ)/20) := by
    apply (F.cells.clean i.val i.property).segment (sample_mem _) hz <;>
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨b,mem_univ _,mem_biUnion.mpr ⟨I,List.mem_toFinset.mpr hi,by simp⟩⟩))
  simp only [cell,he]

theorem cell_hits (hi : I ∈ column s (power b)) (z : ℝ) :
    (∑ i : F.Piece, if z ∈ Set.Ico i.val.lo i.val.hi then (cell I (sample i):ℝ) else 0) =
      if z ∈ Set.Ico ((I.A:ℝ)/20) ((I.B:ℝ)/20) then (I.order:ℝ) else 0 := by
  by_cases hz : z ∈ F.domain
  · obtain ⟨i,hi',hzi⟩ := F.cells.cover _ hz
    let j : F.Piece := ⟨i,hi'⟩
    have he := F.step_here (fun x => (cell I (sample x):ℝ)) (I:=j) hzi
    rw [cell_here F hi _ hzi] at he
    simpa only [Layout.step,Band.mem_iff,Set.mem_Ico,cell,Nat.cast_ite,Nat.cast_zero] using he
  refine (sum_eq_zero (fun i _ => ite_eq_right fun he => hz (F.cells.under _ i.property he))).trans ?_
  symm
  refine ite_eq_right fun he => hz ?_
  have h := (column_check s (pow_mem b)).2 _ hi
  rw [Band.mem_iff,F.start]
  exact ⟨(show (1:ℝ) ≤ I.A/20 by linarith [show (20:ℝ) ≤ I.A by exact_mod_cast h.1]).trans he.1,
    he.2.trans_le ((show (I.B:ℝ)/20 ≤ limit s by
      linarith [show (I.B:ℝ) ≤ 20*(limit s:ℝ) by exact_mod_cast h.2.2.1]).trans F.high)⟩

theorem cell_span (hi : I ∈ column s (power b)) (f : ℝ → ℝ) :
    (∑ i : F.Piece, (cell I (sample i):ℝ) * (f i.val.lo - f i.val.hi)) =
      I.order * (f (I.A/20) - f (I.B/20)) := by
  let S := insert ((I.A:ℝ)/20) (insert ((I.B:ℝ)/20)
    ((univ.image fun i : F.Piece => i.val.lo) ∪ (univ.image fun i : F.Piece => i.val.hi)))
  obtain ⟨u,hu⟩ := interpolate S f
  rw [span_sum univ (fun i : F.Piece => i.val.lo) (fun i => i.val.hi)
    (fun i => (cell I (sample i):ℝ)) hu
    (fun i h => by simp [S])
    (fun i h => by simp [S])
    (fun i _ => i.val.lt)]
  have h := (column_check s (pow_mem b)).2 _ hi
  have he := span_sum (univ : Finset Unit) (fun _ => (I.A:ℝ)/20)
    (fun _ => (I.B:ℝ)/20) (fun _ => (I.order:ℝ)) hu
    (fun _ _ => by simp [S]) (fun _ _ => by simp [S])
    (fun _ _ => div_lt_div_of_pos_right (by exact_mod_cast h.2.1) (by norm_num))
  simpa only [cell_hits F hi,Fintype.sum_unique] using he.symm

def hull (K : ℝ → ℝ → ℝ) (I J : Segment) := rect K I.l I.r J.l J.r

theorem cell_hull (hi : I ∈ column s (power b)) (hj : J ∈ column s (power b))
    (K : ℝ → ℝ → ℝ) :
    (∑ i : F.Piece, ∑ j : F.Piece,
      (cell I (sample i):ℝ) * cell J (sample j) * shell F K i j) =
        I.order * (J.order:ℝ) * hull K I J := by
  let P (x y : ℝ) := K (1/x) (1/y)
  have h (i : F.Piece) :
      (∑ j : F.Piece, (cell I (sample i):ℝ) * cell J (sample j) * shell F K i j) =
      (cell I (sample i):ℝ) * J.order *
        ((P i.val.lo (J.A/20) - P i.val.lo (J.B/20)) -
         (P i.val.hi (J.A/20) - P i.val.hi (J.B/20))) := by
    have he := cell_span F hj (fun y => P i.val.lo y - P i.val.hi y)
    rw [show (P i.val.lo (J.A/20) - P i.val.lo (J.B/20)) -
         (P i.val.hi (J.A/20) - P i.val.hi (J.B/20)) =
        P i.val.lo (J.A/20) - P i.val.hi (J.A/20) -
        (P i.val.lo (J.B/20) - P i.val.hi (J.B/20)) by ring,
      mul_assoc,← he,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold shell rect P
    ring
  simp_rw [h,mul_right_comm (cell I _:ℝ) (J.order:ℝ)]
  rw [← sum_mul,cell_span F hi (fun x => P x (J.A/20) - P x (J.B/20))]
  simp only [P,hull,rect,Segment.r,Segment.l,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_ofNat,one_div,inv_div]
  ring

#print axioms cell_hull
end Charges
end ErdosWoods.Comparison.Orders.Radicals
