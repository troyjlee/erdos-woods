import SelectedCascadeTilt

/-!
# Uniform validity of the edge payment scheme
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

theorem descend :
    ∀ᶠ T in atTop, ∀ r, 0 < r →
      Falls ((path z γ v f T).curve.full r) ((path z γ v f T).line r) := by
  obtain ⟨a,h₁,h₂⟩ := exists_between z.B.lt
  have he (i : Fin N) : a < edgeRate z i := by
    refine h₂.trans_le ?_
    have h : (bandAt z.B (0+1)).lo ≤ (bandAt z.B (i.val+1)).lo :=
      lo_mono z.B (Nat.succ_le_succ (Nat.zero_le _))
    simpa only [lo_succ, bandAt_zero, edgeRate] using h
  filter_upwards [head z γ v f h₁, eventually_gt_atTop 0,
      eventually_all.mpr (fun i => z.eventually_step (sub_pos.mpr (he i)) (-extra γ v i)),
      eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
        eventually_all.mpr (fun h => sep z γ v i j h)))] with T h₀ ht hx hs
  intro r hr i h
  have hl := (falling z γ v f hr T i).mp h
  by_cases hi : i.val = 0
  · have hr' : a ≤ r := le_of_mul_le_mul_right
      (show a*(z.h*T) ≤ r*(z.h*T) by linarith [hx i]) (mul_pos z.pos ht)
    rw [show i.castSucc = 0 by ext;exact hi,prior_zero]
    exact h₀ r hr'
  let j : Fin N := ⟨i.val-1, by omega⟩
  have hj : j < i := by simp only [j,Fin.lt_def];omega
  rw [show i.castSucc = j.succ by ext;simp [j];omega,prior_succ]
  exact (falling z γ v f hr T j).mpr ((hs j i hj).trans_lt hl)

theorem eventually_sound (hv : ∀ i, 0 < v i) :
    ∀ᶠ T in atTop, (path z γ v f T).Sound := by
  filter_upwards [z.eventually_curve γ,descend z γ v f,
    eventually_all.mpr (fun i => z.eventually_step (bandAt z.B (i : Fin N).val).hi_pos
      (γ i.castSucc - γ i.succ))] with T hc hd hs
  refine ⟨hc, ?_, hv, hd⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hc.slope 0
  | succ j =>
    rw [edge_eq,edgeRate]
    linarith [hs j]

#print axioms eventually_sound
end Ledger.Tilt
end ErdosWoods.Comparison.Orders.Cascade
