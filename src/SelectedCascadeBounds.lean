import SelectedCascadeMargin

/-!
# Separation at a fixed frequency edge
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

theorem eventually_margin (hv : ∀ i, 0 < v i) (i : Fin N) :
    ∃ B, ∀ᶠ T in atTop, (path z γ v f T).Margin i B := by
  let M := edgeRate z i + 1
  let c := max 0 (max (z.top i.castSucc + f) (z.top i.succ + f))
  have hm : 0 < M := add_pos (bandAt z.B i.val).hi_pos one_pos
  have hc : 0 ≤ c := le_max_left ..
  refine ⟨c*M,?_⟩
  have hp := sub_pos.mpr ((Nat.cast_lt.mpr i.isLt).trans_le z.large)
  filter_upwards [eventually_sound z γ v f hv,
    z.eventually_step hp f, z.eventually_step one_pos (z.top i.succ + f),
    z.eventually_step one_pos
      ((z.top i.succ+f)*M + γ i.succ - γ i.castSucc + v i.castSucc)] with T hs ht hu he
  refine Flight.Margin.create (M:=M) (c:=c) hs ?_
    (mul_nonneg hc hm.le) ?_ ?_ hc le_rfl ?_ ?_
  · simp only [path,Fin.val_castSucc]
    exact sub_nonneg.mpr ht
  · simp only [path,Trajectory.curve]
    unfold c
    exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · simp only [path,Trajectory.curve]
    unfold c
    exact le_max_of_le_right (le_max_of_le_right (by linarith))
  · simp only [path,Trajectory.curve,Fin.val_succ,Fin.val_castSucc]
    push_cast
    linarith only [hu]
  rw [edge_eq]
  simp only [path,Trajectory.curve,Fin.val_succ,Fin.val_castSucc]
  push_cast
  unfold M at he ⊢
  linarith only [he]

end Ledger.Tilt
end ErdosWoods.Comparison.Orders.Cascade
