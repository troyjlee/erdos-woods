module

public import Grid.Comparison.SixShared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting shared gains and their refunds

There is one selected shift per contributing (band, prime) pair.
Every selected overlap covers the whole high band, which has order
one. Aggregate the costs by prime before applying row weights.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real

noncomputable def share (s : Size) (f : Slot → Shift → ℝ) : ℝ :=
  (s.slots.map fun x => (x.mass s:ℝ) * (x.shifts.map (f x)).sum).sum

def shareRat (s : Size) (f : Slot → Shift → ℚ) : ℚ :=
  (s.slots.map fun x => x.mass s * (x.shifts.map (f x)).sum).sum

theorem shareRat_cast (s : Size) (f : Slot → Shift → ℚ) :
    (shareRat s f:ℝ) = share s (fun x w => (f x w:ℝ)) := by
  simp only [shareRat,share,rat_sum,Rat.cast_mul]

theorem share_mono (s : Size) {f g : Slot → Shift → ℝ}
    (h : ∀ x ∈ s.slots, ∀ w ∈ x.shifts, f x w ≤ g x w) :
    share s f ≤ share s g := by
  refine map_bound _ (fun x hx => mul_le_mul_of_nonneg_left (map_bound _ (h x hx)) ?_)
  exact_mod_cast (Slot.mass_pos hx).le

theorem share_zero (s : Size) : share s (fun _ _ => 0) = 0 := by
  simp [share]

theorem sum_list_swap {α : Type} (A : Finset ℕ) (xs : List α) (f : ℕ → α → ℝ) :
    ∑ p ∈ A, (xs.map (f p)).sum = (xs.map fun x => ∑ p ∈ A, f p x).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

theorem share_swap (s : Size) (A : Finset ℕ) (f : ℕ → Slot → Shift → ℝ) :
    ∑ p ∈ A, share s (f p) = share s (fun x w => ∑ p ∈ A, f p x w) := by
  unfold share
  rw [sum_list_swap A s.slots (fun p x => (x.mass s:ℝ) * (x.shifts.map (f p x)).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [← mul_sum,sum_list_swap A x.shifts (fun p => f p x)]

noncomputable def shared (s : Size) : ℝ := share s (fun _ w => log w.p)

def sharedLo (s : Size) : ℚ := shareRat s (fun _ w => Directed.lo w.p)

noncomputable def debit (x : Slot) (w : Shift) : ℝ :=
  if x.order < w.q then 0 else log w.p

noncomputable def correction (s : Size) (p : ℕ) : ℝ :=
  share s (fun x w => if p = w.p then debit x w else 0)

noncomputable def refunds (s : Size) : ℝ := share s debit

def refundsHi (s : Size) : ℚ :=
  shareRat s (fun x w => if x.order < w.q then 0 else Directed.hi w.p)

theorem shared_lower (s : Size) : (sharedLo s:ℝ) ≤ shared s := by
  rw [sharedLo,shareRat_cast,shared]
  apply share_mono
  intro _ _ w _
  simpa using (Directed.bounds (w.p:ℚ)).1

theorem refunds_upper (s : Size) : refunds s ≤ (refundsHi s:ℝ) := by
  rw [refundsHi,shareRat_cast,refunds]
  apply share_mono
  intro x _ w _
  unfold debit
  split
  · simp
  simpa using (Directed.bounds (w.p:ℚ)).2

theorem debit_nonneg {s : Size} {x : Slot} (hx : x ∈ s.slots)
    {w : Shift} (hw : w ∈ x.shifts) : 0 ≤ debit x w := by
  unfold debit
  split
  · exact le_rfl
  exact log_nonneg (by exact_mod_cast (Shift.selected hx hw).2.1.one_le)

theorem correction_nonneg (s : Size) (p : ℕ) : 0 ≤ correction s p := by
  rw [← share_zero s,correction]
  apply share_mono
  intro x hx w hw
  split
  · exact debit_nonneg hx hw
  exact le_rfl

theorem sum_correction_le (s : Size) (A : Finset ℕ) :
    ∑ p ∈ A, correction s p ≤ refunds s := by
  rw [show (fun p => correction s p) =
    fun p => share s (fun x w => if p = w.p then debit x w else 0) by rfl]
  rw [share_swap s A (fun p x w => if p = w.p then debit x w else 0),refunds]
  apply share_mono
  intro x hx w hw
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact debit_nonneg hx hw

end ErdosWoods.Comparison.Four.Spectral
