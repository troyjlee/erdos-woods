module

public import Grid.Comparison.SixIntegralLayers
public import Grid.Comparison.SixShareSum
import Mathlib.Tactic.Ring

/-!
# One credit for a selected shift

If the prime is measured, the credit requires enough Taylor depth.
This selection is made once per slot and prime. When the resulting
integral is multiplied by log p, the omitted shifts are precisely
those counted by `correction`.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Finset

def primeShare (s : Size) (p : ℕ) : ℝ :=
  share s fun _ w => if p = w.p then log w.p else 0

theorem sum_primeShare (s : Size) (A : Finset ℕ)
    (h : ∀ x ∈ s.slots, ∀ w ∈ x.shifts, w.p ∈ A) :
    ∑ p ∈ A, primeShare s p = shared s := by
  unfold primeShare shared
  rw [share_swap s A (fun p _ w => if p = w.p then log w.p else 0)]
  unfold share
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg ((x.mass s:ℝ) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  dsimp only
  rw [sum_ite_eq',ite_eq_left (h x hx w hw)]

theorem primeShare_small (s : Size) {p : ℕ} (hp : p < 5) : primeShare s p = 0 := by
  rw [← share_zero s]
  unfold primeShare share
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg ((x.mass s:ℝ) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact ite_eq_right (hp.trans_le (Shift.selected hx hw).1).ne

theorem correction_small (s : Size) {p : ℕ} (hp : p < 5) : correction s p = 0 := by
  rw [← share_zero s]
  unfold correction share
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg ((x.mass s:ℝ) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact ite_eq_right (hp.trans_le (Shift.selected hx hw).1).ne

def shiftCredit (p e : ℕ) (x : Slot) : ℝ :=
  if ∃ w ∈ x.shifts, p = w.p ∧ (e = 0 ∨ x.order < w.q) then 1 else 0

theorem shiftCredit_of_mem {p e : ℕ} {x : Slot} {w : Shift} (hw : w ∈ x.shifts)
    (hp : p = w.p) (hc : e = 0 ∨ x.order < w.q) : shiftCredit p e x = 1 :=
  ite_eq_left ⟨w,hw,hp,hc⟩

theorem shiftCredit_main (p e : ℕ) : shiftCredit p e Size.mainSlot = 0 := by
  unfold shiftCredit
  apply ite_eq_right
  rintro ⟨w,hw,_⟩
  have h := (Shift.selected (Size.main_mem .n8) hw).2.2.2.2.1
  simp [Size.mainSlot] at h

theorem shiftCredit_small {s : Size} {x : Slot} (hx : x ∈ s.slots) {p : ℕ} (hp : p < 5)
    (e : ℕ) : shiftCredit p e x = 0 := by
  apply ite_eq_right
  rintro ⟨w,hw,rfl,_⟩
  exact hp.not_ge (Shift.selected hx hw).1

private def claimed (p e : ℕ) (x : Slot) (w : Shift) : ℝ :=
  if p = w.p ∧ (e = 0 ∨ x.order < w.q) then 1 else 0

private theorem single_shift (p e : ℕ) (x : Slot) (xs : List Shift)
    (hn : (xs.map Shift.p).Nodup) :
    (xs.map (claimed p e x)).sum =
      if ∃ w ∈ xs, p = w.p ∧ (e = 0 ∨ x.order < w.q) then (1:ℝ) else 0 := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, ih hn.2]
    simp only [claimed]
    by_cases hit : p = w.p ∧ (e = 0 ∨ x.order < w.q)
    · have gone : ¬ ∃ u ∈ ws, p = u.p ∧ (e = 0 ∨ x.order < u.q) := by
        rintro ⟨u,hu,eq,_⟩
        exact hn.1 (List.mem_map.mpr ⟨u,hu,eq.symm.trans hit.1⟩)
      rw [ite_eq_right gone]
      simp [hit]
    · simp [hit]

theorem shiftCredit_sum {s : Size} {x : Slot} (hx : x ∈ s.slots) (p e : ℕ) :
    shiftCredit p e x = (x.shifts.map fun w =>
      if p = w.p ∧ (e = 0 ∨ x.order < w.q) then (1:ℝ) else 0).sum :=
  (single_shift p e x x.shifts (shift_checks hx).1).symm

private theorem integrated (s : Size) (p e : ℕ) :
    s.integrate (fun x _ => shiftCredit p e x) = share s (claimed p e) := by
  unfold Size.integrate share
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [Slot.integrate_const hx, mul_comm, single_shift p e x x.shifts (shift_checks hx).1]
  rfl

private theorem share_mul (s : Size) (f : Slot → Shift → ℝ) (r : ℝ) :
    share s f * r = share s (fun x w => f x w * r) := by
  unfold share
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only
  rw [List.sum_map_mul_right,mul_assoc]

private theorem share_add (s : Size) (f g : Slot → Shift → ℝ) :
    share s f + share s g = share s (fun x w => f x w + g x w) := by
  unfold share
  simp_rw [List.sum_map_add,mul_add]
  rw [List.sum_map_add]

theorem shiftCredit_integral (s : Size) (p e : ℕ) :
    s.integrate (fun x _ => shiftCredit p e x) * log p =
      primeShare s p - if e = 0 then 0 else correction s p := by
  rw [integrated,share_mul,eq_sub_iff_add_eq]
  by_cases he : e = 0
  · rw [ite_eq_left he, add_zero]
    unfold primeShare
    congr 1
    funext x w
    unfold claimed
    by_cases h : p = w.p <;> simp [h,he]
  · rw [ite_eq_right he, correction, share_add]
    unfold primeShare
    congr 1
    funext x w
    unfold claimed debit
    by_cases h : p = w.p <;> by_cases dep : x.order < w.q <;> simp [h,he,dep]

end ErdosWoods.Comparison.Four.Spectral
