import SelectedNullExtension

/-!
# Reciprocal-frequency tails on disjoint bands
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {ι : Type} {s : Size}

theorem widths_le (I : ι → Band) (S : Finset ι)
    (h : ∀ i j, i ≠ j → Disjoint (I i : Set ℝ) (I j : Set ℝ)) {z : ℝ} (hz : 0 < z)
    (hs : ∀ i ∈ S, z ≤ (I i).lo) : ∑ i ∈ S, (I i).width ≤ 1/z := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp;positivity
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => (I j).lo) hS
    have hrest (j) (hj : j ∈ S.erase i) : (I i).hi ≤ (I j).lo := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact le_of_not_gt fun he => Set.disjoint_left.mp (h _ _ hne)
        (I j).lo_mem (show (I j).lo ∈ I i from ⟨hmin j hj,he⟩)
    have hn := ih (S.erase i) (erase_ssubset hi) (I i).hi_pos hrest
    rw [← add_sum_erase _ _ hi,Band.width]
    linarith [one_div_le_one_div_of_le hz (hs i hi)]

theorem Test.widths [Fintype ι] (I : ι → Band)
    (h : ∀ i j, i ≠ j → Disjoint (I i : Set ℝ) (I j : Set ℝ)) :
    Test (fun i => (I i).lo) (fun i => (I i).width) := by
  refine ⟨fun i => (I i).pos.le,fun i => (I i).width_pos.le,fun z hz => ?_⟩
  rw [← sum_filter]
  exact widths_le I _ h hz fun i hi => (mem_filter.mp hi).2

theorem Test.layout (A : Layout s) :
    Test (fun i : A.Piece => i.val.lo) (fun i => i.val.width) :=
  Test.widths (fun i : A.Piece => i.val) fun i j he =>
    A.cells.apart _ i.property _ j.property fun e => he (Subtype.ext e)

end ErdosWoods.Comparison.Orders.Null
