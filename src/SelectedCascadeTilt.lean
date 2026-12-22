import SelectedCascadeFlightCost
import OAI.NumberTheory.Beal.Sensor.Trajectory

/-!
# Successive drops of shifted noise lines

The slope gap along a sensor path is the adjoining frequency
times the large spacing, up to a bounded constant. Its sign changes
only once at each fixed frequency, uniformly for large spacings.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Profile Filter
namespace Ledger.Tilt

variable {N : ℕ} (z : Trajectory N)
    (γ v : Fin (N+1) → ℝ) (f : ℝ)

def path (T : ℝ) : Flight N where
  curve := z.curve γ T
  level i := (z.off - i.val) * (z.h*T) - f
  rank := v

def edgeRate (i : Fin N) := (bandAt z.B i.val).hi

def extra (i : Fin N) :=
  γ i.succ - γ i.castSucc - v i.succ + v i.castSucc

theorem edge_eq (T : ℝ) (i : Fin N) :
    (path z γ v f T).edge i.succ =
      edgeRate z i * (z.h*T) + γ i.succ - γ i.castSucc := by
  rw [Flight.edge_succ]
  simp only [path,Trajectory.curve,Fin.val_succ,Fin.val_castSucc,rate_succ,edgeRate]
  ring

theorem falling {r : ℝ} (hr : 0 < r) (T : ℝ) (i : Fin N) :
    (path z γ v f T).line r i.succ < (path z γ v f T).line r i.castSucc ↔
      edgeRate z i * (z.h*T) + extra γ v i < r * (z.h*T) := by
  simp only [Flight.line,path,Trajectory.curve,Fin.val_succ,Fin.val_castSucc,
    rate_succ,edgeRate,extra]
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

theorem sep (i j : Fin N) (h : i < j) :
    ∀ᶠ T in atTop, edgeRate z i * (z.h*T) + extra γ v i ≤
      edgeRate z j * (z.h*T) + extra γ v j := by
  have h' : edgeRate z i < edgeRate z j := by
    apply lt_of_le_of_lt _ (bandAt z.B j.val).lt
    rw [edgeRate,← lo_succ]
    exact lo_mono z.B h
  filter_upwards [z.eventually_step (sub_pos.mpr h') (extra γ v i - extra γ v j)] with T ht
  linarith

theorem head {a : ℝ} (ha : z.B.lo < a) :
    ∀ᶠ T in atTop, ∀ r ≥ a,
      (path z γ v f T).line r 0 < (path z γ v f T).curve.full r := by
  have h0 : 0 < a := z.B.pos.trans ha
  have hδ : 0 < 1 - z.B.lo/a := sub_pos.mpr ((div_lt_one h0).mpr ha)
  let b := z.off + rate z.B 0 / a
  let c := -f + (γ 0 - v 0) / a
  filter_upwards [z.eventually_step (rate_pos z.B 0) (v 0-γ 0),
      z.eventually_step one_pos (c+1),
      (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (b+1)),
      eventually_gt_atTop 0] with T ht hs hu hT
  intro r hr
  have hs' := mul_le_mul_of_nonneg_right (show b+1 ≤ (1-z.B.lo/a)*T from hu)
    (mul_pos z.pos hT).le
  have hmain : b*(z.h*T)+c < (1-z.B.lo/a)*(z.h*T^2) := by linarith
  have hL : (path z γ v f T).line r 0 ≤ b*(z.h*T)+c := by
    simp only [Flight.line,path,Trajectory.curve,Fin.val_zero,Nat.cast_zero,b,c]
    have hk := div_le_div_of_nonneg_left
      (show 0 ≤ rate z.B 0 * (z.h*T) + γ 0 - v 0 by linarith) h0 hr
    calc
      _ ≤ (z.off - 0) * (z.h*T) - f + (rate z.B 0 * (z.h*T)+γ 0 - v 0)/a :=
        add_le_add le_rfl hk
      _ = _ := by ring
  apply lt_of_lt_of_le (hL.trans_lt hmain)
  change _ ≤ (z.curve γ T).full r
  rw [z.full]
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_left z.B.pos.le h0 hr) _)
    (mul_nonneg z.pos.le (sq_nonneg T))) (le_max_right ..)

end Ledger.Tilt
end ErdosWoods.Comparison.Orders.Cascade
