import SelectedCascadeLedger
import OAI.NumberTheory.Beal.Sensor.Toll

/-!
# Edge profiles

A row is heard up to the greater of its base level and the original
capped profile pulled back to the row. Raising it to supply the preceding
base level incurs a defect. These defects are paid by the original
residual alone, pointwise in the frequency.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Profile Sensor
namespace Ledger

variable {N : ℕ}

structure Flight (N : ℕ) where
  curve : Curve N
  level : Fin (N+1) → ℝ
  rank : Fin (N+1) → ℝ

namespace Flight

variable (f : Flight N)

def start (i : Fin (N+1)) (r : ℝ) :=
  max 0 (f.level i - f.rank i / r)

def low (i : Fin (N+1)) (r : ℝ) :=
  max (f.start i r) (max 0 (f.curve.cap r - f.curve.slope i / r))

def source (i : Fin (N+1)) (r : ℝ) :=
  prior (f.curve.full r) (fun j => f.start j r) i

def edge (i : Fin (N+1)) :=
  Beam.Links.diff f.curve.slope i

def high (i : Fin (N+1)) (r : ℝ) :=
  max (f.low i r) (max 0 (f.source i r - f.edge i / r))

def line (r : ℝ) (i : Fin (N+1)) :=
  f.level i + (f.curve.slope i - f.rank i) / r

structure Sound : Prop where
  valid : f.curve.Valid
  edge_nonneg : ∀ i, 0 ≤ f.edge i
  rank_pos : ∀ i, 0 < f.rank i
  descend : ∀ r, 0 < r → Falls (f.curve.full r) (f.line r)

@[simp] theorem source_zero (r : ℝ) : f.source 0 r = f.curve.full r := rfl

@[simp] theorem source_succ (i : Fin N) (r : ℝ) :
    f.source i.succ r = f.start i.castSucc r := prior_succ ..

@[simp] theorem edge_zero : f.edge 0 = f.curve.slope 0 := rfl

@[simp] theorem edge_succ (i : Fin N) :
    f.edge i.succ = f.curve.slope i.succ - f.curve.slope i.castSucc :=
  Beam.Links.diff_succ ..

variable {f} (hf : f.Sound)
include hf

theorem radial_start (i) : Radial 0 (f.start i) := Radial.hinge _ _ (hf.rank_pos i)

theorem radial_low (i) : Radial 0 (f.low i) :=
  (radial_start hf i).sup (hf.valid.radial_cap.tilt (hf.valid.slope i))

theorem radial_source (i) : Radial 0 (f.source i) := by
  cases i using Fin.cases with
  | zero => exact hf.valid.radial_full
  | succ j =>
    simp only [show f.source j.succ = f.start j.castSucc by funext r; rw [source_succ]]
    exact radial_start hf j.castSucc

theorem radial_high (i) : Radial 0 (f.high i) :=
  (radial_low hf i).sup ((radial_source hf i).tilt (hf.edge_nonneg i))

theorem loss (i) {r : ℝ} (hr : 0 < r) :
    f.high i r - f.low i r ≤ max 0 (prior (f.curve.full r) (f.line r) i -
      max (f.line r i) (f.curve.cap r)) := by
  have hn := (radial_low hf i).le hr
  have hl : max (f.line r i) (f.curve.cap r) ≤ f.low i r + f.curve.slope i / r := by
    unfold line low start
    rw [sub_div]
    grind
  have h0 := le_max_left 0 (prior (f.curve.full r) (f.line r) i -
    max (f.line r i) (f.curve.cap r))
  rw [high, sub_le_iff_le_add]
  apply max_le (le_add_of_nonneg_left h0)
  apply max_le (add_nonneg h0 hn)
  cases i using Fin.cases with
  | zero =>
    simp only [prior_zero,source_zero,edge_zero]
    grind
  | succ j =>
    have hq := div_nonneg (hf.edge_nonneg j.succ) hr.le
    rw [source_succ,prior_succ,start]
    rw [edge_succ,sub_div] at hq ⊢
    unfold line at hl ⊢
    simp only [sub_div] at hl ⊢
    grind

theorem budget {r : ℝ} (hr : 0 < r) :
    ∑ i, (f.high i r - f.low i r) ≤ f.curve.resid r :=
  le_trans (sum_le_sum (fun i _ => loss hf i hr))
    (telescope (f.curve.cap_le_full r) (hf.descend r hr))

end Flight
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
