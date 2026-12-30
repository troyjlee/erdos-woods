import Grid.Comparison.SixCatalog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local estimates for a pair of consecutive-square ratios

The first and first negative rows exchange the roles of the outer product
and the squared centre. At each prime at most one of these integers has
positive valuation. We keep separate rates for the two positions, and
deduct an additional amount for repeated prime factors above three.
-/

set_option autoImplicit false
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral

/-- A pair of row weights, the two costs per prime, the discounts for repeated
factors and two exceptional costs. All fields are in the calibration units. -/
structure Rates where
  left : ℕ
  right : ℕ
  outer : ℕ
  middle : ℕ
  outerSave : ℕ
  middleSave : ℕ
  atTwo : ℕ
  atThree : ℕ
  outerDepth : ℕ
  middleDepth : ℕ
  withSmall : Bool := false

namespace Rates

variable (w : Rates) (C : Calibration)

def charge (p a b : ℕ) : ℕ :=
  w.left * C.loss p .first (a, 2*b) + w.right * C.loss p .firstNeg (2*b, a)

def appears (a : ℕ) : ℕ := if a = 0 then 0 else 1

def repeats (n p a : ℕ) : ℕ := if 5 ≤ p then min (a-1) n else 0

/-- Some calibrations also charge repeated factors at 2 and 3. -/
def depth (n p a : ℕ) : ℕ :=
  if w.withSmall then min (a-1) n else repeats n p a

def Check (p a b : ℕ) : Prop :=
  w.charge C p a b + w.outerSave * w.depth w.outerDepth p a + w.middleSave * w.depth w.middleDepth p b ≤
    w.outer * appears a + w.middle * appears b +
    (if p = 2 then w.atTwo else 0) + (if p = 3 then w.atThree else 0)

def Valid : Prop :=
  C.Decreasing ∧ w.outerDepth ≤ 11 ∧ w.middleDepth ≤ 11 ∧
    ∀ p ∈ [2,3,5], ∀ e ∈ List.range 13, w.Check C p e 0 ∧ w.Check C p 0 e

instance : Decidable (w.Valid C) := by
  unfold Valid Check
  infer_instance

private theorem loss_mono {p a b x z : ℕ} (h : C.Decreasing) (j : Row)
    (ha : min a 4 = min x 4) (hb : min b 4 = min z 4)
    (hx : x ≤ a) (hz : z ≤ b) :
    C.loss p j (a,b) ≤ C.loss p j (x,z) := by
  have za : a = 0 ↔ x = 0 := by omega
  have zb : b = 0 ↔ z = 0 := by omega
  simp only [Calibration.loss]
  split
  · apply Nat.add_le_add
    · by_cases h₀ : x = 0
      · rw [za.mpr h₀, h₀]
      exact h.subseq (by omega) hx
    · by_cases h₀ : z = 0
      · rw [zb.mpr h₀, h₀]
      exact C.V_subseq (by omega) hz
  have eq : C.exceptional p a = C.exceptional p x := by
    unfold Calibration.exceptional
    split_ifs <;> first | rfl | omega
  simp only [Calibration.special, za, zb, eq]
  split_ifs <;> first | exact le_rfl | exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hz _)

private theorem clipped {p a b : ℕ} (h : C.Decreasing) :
    w.charge C p a b ≤ w.charge C (min p 5) (min a 12) (min b 12) := by
  have eq (j : Row) (u : Site) : C.loss (min p 5) j u = C.loss p j u := by
    by_cases hp : 5 ≤ p
    · simp [Calibration.loss, hp]
    rw [min_eq_left (by omega : p ≤ 5)]
  unfold charge
  rw [eq, eq]
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;> apply loss_mono C h <;> omega

variable {w C}

theorem Valid.bound (h : w.Valid C) {p a b : ℕ} (hp : p.Prime) (hab : a = 0 ∨ b = 0) :
    w.Check C p a b := by
  have two := hp.two_le
  have four : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have hs : min p 5 ∈ [2,3,5] := by simp; omega
  have small : w.Check C (min p 5) (min a 12) (min b 12) := by
    rcases hab with rfl | rfl
    · exact (h.2.2.2 _ hs _ (List.mem_range.mpr (by omega : min b 12 < 13))).2
    · exact (h.2.2.2 _ hs _ (List.mem_range.mpr (by omega : min a 12 < 13))).1
  have ha := h.2.1
  have hb := h.2.2.1
  have same₁ : w.depth w.outerDepth (min p 5) (min a 12) = w.depth w.outerDepth p a := by
    unfold depth repeats; split_ifs <;> omega
  have same₂ : w.depth w.middleDepth (min p 5) (min b 12) = w.depth w.middleDepth p b := by
    unfold depth repeats; split_ifs <;> omega
  have same (c : ℕ) : appears (min c 12) = appears c := by
    unfold appears; split_ifs <;> omega
  unfold Check at *
  simp only [same₁, same₂, same,
    show (min p 5 = 2) = (p = 2) by apply propext; omega,
    show (min p 5 = 3) = (p = 3) by apply propext; omega] at small
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (clipped w C h.1) _) _) small

end Rates
end ErdosWoods.Three
