import SpectralIntervals

/-!
# Residue rows and their prefix sums

The rows vanish strictly below the diagonal. On every initial segment
their sums are the residues for that segment, while their column sums
are exactly the interval widths.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

def before (i : D) := univ.filter (· < i)

@[simp] theorem mem_before : i ∈ before j ↔ i < j := by simp [before]

def W : Matrix D D ℝ := Matrix.of fun i j =>
  (if i = j then J.residue (before j) j else 0) -
  (if i < j then J.mass j * (J.residue (before j) i / (J.b j - J.b i)) else 0)

@[simp] theorem diagonal (i : D) : J.W i i = J.residue (before i) i := by simp [W]
theorem upper (h : j < i) : J.W i j = 0 := by simp [W,h.ne',h.not_gt]

theorem column (j : D) : ∑ i, J.W i j = J.mass j := by
  have e : j ∉ before j := by simp
  have hf := J.partial_fractions (before j) (J.b j)
    (fun i hi => J.increasing.injective.ne (mem_before.mp hi).ne')
  have h : J.residue (before j) j =
      J.mass j * (1 + ∑ i ∈ before j, J.residue (before j) i / (J.b j-J.b i)) := by
    rw [residue,erase_eq_of_notMem e,hf]
  simp only [W,of_apply,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    ←sum_filter,←mul_sum]
  change J.residue (before j) j - J.mass j * (∑ i ∈ before j,
    J.residue (before j) i / (J.b j-J.b i)) = _
  rw [h]
  ring

theorem advance (h : i < j) :
    J.residue (before j) i + J.W i j = J.residue (insert j (before j)) i := by
  rw [J.insert_other h.ne' (by simp)]
  simp only [W,of_apply,ite_eq_right h.ne,ite_eq_left h,zero_sub,ratio,mass]
  have hn := sub_ne_zero.mpr (J.increasing h).ne
  rw [show J.b j - J.b i = -(J.b i-J.b j) by ring]
  field_simp
  ring

theorem initial (i : D) (s : Finset D) (hc : ∀ j ∈ s, ∀ k < j, k ∈ s) :
    ∑ j ∈ s, J.W i j = if i ∈ s then J.residue s i else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    let j := s.max' hs
    have hj : j ∈ s := max'_mem s hs
    have eq : insert j (before j) = s := by
      ext l
      rw [mem_insert,mem_before]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ hj) (hc _ hj _),
        fun h => (le_max' s l h).eq_or_lt⟩
    have ss : before j ⊂ s :=
      ⟨fun l hl => hc _ hj _ (mem_before.mp hl),fun h => (lt_irrefl j) (mem_before.mp (h hj))⟩
    have hh := ih _ ss (fun x hx k hk => mem_before.mpr (hk.trans (mem_before.mp hx)))
    rw [←eq,sum_insert (by simp),hh,add_comm]
    rcases lt_trichotomy i j with h|rfl|h
    · simp only [mem_before,h,ite_true,mem_insert,or_true]
      exact J.advance h
    · simp [residue,erase_eq_of_notMem]
    · simp [J.upper h,h.not_gt,h.ne']

theorem rows (i : D) : ∑ j, J.W i j = J.residue univ i := by
  simpa only [mem_univ,ite_true] using J.initial i univ (by simp)

theorem row_prefix (i j : D) :
    ∑ k ∈ before j, J.W i k = if i < j then J.residue (before j) i else 0 := by
  simp only [J.initial i (before j) (fun k hk l hl => mem_before.mpr (hl.trans (mem_before.mp hk))),mem_before]

#print axioms rows
#print axioms column
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
