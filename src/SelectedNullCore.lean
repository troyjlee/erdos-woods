import SelectedNullPairing

/-!
# The uniform lattice of bounded frequency tests

Every marked interval in the extended arrangement has precisely one
lattice step. Only a fixed finite number meet the original core.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}


namespace Outer
variable (o : Outer F D H N)


def index (D : ℕ) (i : F.Piece) := ⌊D*i.val.lo⌋₊

include o

theorem left (i : F.Piece) : (index D i:ℝ) = D*i.val.lo := by
  obtain ⟨n,h⟩ := (o.resolves i).1
  rw [index,h,Nat.floor_natCast]

theorem right (i : F.Piece) : (↑(index D i+1:ℕ):ℝ) = D*i.val.hi := by
  obtain ⟨n,h⟩ := (o.resolves i).2
  have hd : (0:ℝ)<D := by exact_mod_cast o.resolution
  have hl : (index D i:ℝ) < n := by
    rw [o.left i,← h]
    exact mul_lt_mul_of_pos_left i.val.lt hd
  have hl' : index D i < n := by exact_mod_cast hl
  have hu : n ≤ index D i + 1 := by
    by_contra! hu
    let x := (↑(index D i+1:ℕ):ℝ)/D
    have hx : x ∈ i.val := by
      rw [Band.mem_iff]
      constructor
      · rw [le_div_iff₀ hd,mul_comm,← o.left i]
        exact_mod_cast Nat.le_succ _
      rw [div_lt_iff₀ hd,mul_comm,h]
      exact_mod_cast hu
    have he := o.level i _ hx
    rw [show (D:ℝ)*x = (index D i+1:ℕ) from mul_div_cancel₀ _ hd.ne',Nat.floor_natCast] at he
    exact (Nat.succ_ne_self _) he
  rw [h,show index D i+1=n by omega]

theorem index_inj : Function.Injective (index (F:=F) D) := by
  intro i j h
  have he : i.val.lo = j.val.lo := mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      o.resolution.ne' : (D:ℝ) ≠ 0) (by rw [← o.left,← o.left,h])
  by_contra hn
  exact Set.disjoint_left.mp (F.cells.apart _ i.property _ j.property fun e => hn (Subtype.ext e))
    i.val.lo_mem (he.symm ▸ j.val.lo_mem)

theorem before (i : F.Piece) (h : i.val.lo < H) : index D i ∈ range (D*H) := by
  have hd : (0:ℝ)<D := by exact_mod_cast o.resolution
  rw [mem_range,← Nat.cast_lt (α:=ℝ),o.left,Nat.cast_mul]
  exact mul_lt_mul_of_pos_left h hd

theorem shrink (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (g : F.Piece → ℝ) (h : ∀ i, g i ≤ f (index D i))
    (hz : ∀ i : F.Piece, (H:ℝ) ≤ i.val.lo → g i = 0) :
    ∑ i, g i ≤ ∑ k ∈ range (D*H), f k := by
  let T := univ.filter fun i : F.Piece => i.val.lo < H
  have he : ∑ i ∈ T, g i = ∑ i, g i := by
    refine sum_subset (subset_univ _) fun i _ hi => hz i (le_of_not_gt fun h => ?_)
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [← he]
  refine (sum_le_sum (s:=T) (fun i _ => h i)).trans ?_
  rw [← sum_image o.index_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg
    (image_subset_iff.mpr fun i hi => o.before i (mem_filter.mp hi).2)
    (fun i _ _ => hf i)

theorem lo (i : F.Piece) : i.val.lo = (index D i:ℝ)/D := by
  rw [o.left,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr o.resolution.ne')]

theorem hi (i : F.Piece) : i.val.hi = (↑(index D i+1:ℕ):ℝ)/D := by
  rw [o.right,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr o.resolution.ne')]

#print axioms shrink
end Outer
end ErdosWoods.Comparison.Orders.Null
