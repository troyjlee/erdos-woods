import SelectedCascadeSound

/-!
# Sending neighboring readings through one transition

Each full-sector column acquires its raised input once, for all
output rows. We use the raised inputs also to meet the cap part of
off-diagonal requests. A strict frequency gap on either side of the
transition pays any bounded score loss there.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor
namespace Ledger.Flight

variable {N : ℕ} {f g : Flight N} {i j : Fin N} {d : ℝ}

def Reaches (f : Flight N) (i : Fin N) (g : Flight N) (j : Fin N) (d : ℝ) :=
  ∀ r, 0 < r → f.low i.castSucc r ≤ g.high j.succ r + d/r

/-- Both bounds use the same fixed constant at all frequencies. -/
structure Margin (f : Flight N) (i : Fin N) (B : ℝ) : Prop where
  above (r) : 0 < r → f.low i.castSucc r ≤ f.level i.castSucc + B/r
  below (r) : 0 < r → f.low i.castSucc r ≤ max (f.start i.castSucc r)
    (f.level i.succ + (f.edge i.succ + B)/r)

theorem high_start (f : Flight N) (i : Fin N) (r : ℝ) :
    f.level i.castSucc - f.rank i.castSucc / r ≤ f.high i.succ r + f.edge i.succ / r := by
  unfold high
  rw [source_succ,start]
  grind

theorem high_end (f : Flight N) (i : Fin N) (r : ℝ) :
    f.level i.succ - f.rank i.succ/r ≤ f.high i.succ r := by
  unfold high low start
  grind

theorem high_nonneg (f : Flight N) (i : Fin (N+1)) (r : ℝ) :
    0 ≤ f.high i r := le_trans (le_max_left ..) (le_max_right ..)

theorem parallel (h₁ : f.level i.castSucc = g.level j.castSucc)
    (hd : 0 ≤ d) (he : g.edge j.succ + g.rank j.castSucc - f.rank i.castSucc ≤ d)
    {r : ℝ} (hr : 0 < r) :
    f.start i.castSucc r ≤ g.high j.succ r + d/r := by
  unfold start
  rw [h₁]
  apply max_le (add_nonneg (g.high_nonneg ..) (div_nonneg hd hr.le))
  have h := div_le_div_of_nonneg_right he hr.le
  rw [sub_div,add_div] at h
  linarith only [g.high_start j r,h]

theorem diagonal (hf : f.Sound) (i : Fin N) (he : f.edge i.succ ≤ d) :
    f.Reaches i f i d := by
  intro r hr
  have hd := (hf.edge_nonneg i.succ).trans he
  unfold low
  refine max_le (parallel rfl hd (by simpa using he) hr) (max_le
    (add_nonneg (f.high_nonneg ..) (div_nonneg hd hr.le)) ?_)
  have h := div_le_div_of_nonneg_right he hr.le
  rw [edge_succ,sub_div] at h
  have hh : f.curve.cap r - f.curve.slope i.succ / r ≤ f.high i.succ r :=
    le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_left ..))
  linarith only [h,hh]

theorem forward {B : ℝ} (hf : f.Margin i B)
    (h₁ : f.level i.castSucc = g.level j.castSucc)
    (hd : g.edge j.succ + g.rank j.castSucc + B ≤ d) :
    f.Reaches i g j d := by
  intro r hr
  refine (hf.above r hr).trans ?_
  rw [h₁]
  have h := div_le_div_of_nonneg_right hd hr.le
  rw [add_div,add_div] at h
  linarith only [g.high_start j r,h]

theorem reverse {B : ℝ} (hf : f.Margin i B)
    (h₁ : f.level i.castSucc = g.level j.castSucc)
    (h₂ : f.level i.succ = g.level j.succ)
    (hd : 0 ≤ d) (he : g.edge j.succ + g.rank j.castSucc - f.rank i.castSucc ≤ d)
    (hb : f.edge i.succ + B + g.rank j.succ ≤ d) : f.Reaches i g j d := by
  intro r hr
  refine (hf.below r hr).trans (max_le (parallel h₁ hd he hr) ?_)
  rw [h₂]
  have h := div_le_div_of_nonneg_right hb hr.le
  rw [add_div] at h
  linarith only [g.high_end j r,h]

end Ledger.Flight
end ErdosWoods.Comparison.Orders.Cascade
