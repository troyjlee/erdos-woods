module
public import OAI.NumberTheory.Beal.Sensor.Bracket
import all OAI.NumberTheory.Beal.Sensor.FormulaLimit

/-!
# Taking the sensor limit without changing the transmitted requests

The one-sided bound asks only for the original backing capacity,
regardless of the signals transmitted in its place.
-/

public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}

open Asymptotic Topology

def settled (S : P.Schedule v κ) [Fintype J] [Fintype D] (T ε : ℝ) : Prop :=
  S.OK T ∧ ∀ {L : ScaledModel v κ} (R : S.Run T L),
    R.backing + const L.u (S.error T false) ≤ P.baseline S.h T L R.b +
      const L.u (ε - P.correction v κ S.β)

theorem eventually_settled [Fintype J] [Fintype D] [Bose] (S : P.Schedule v κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, settled S t ε := by
  have he := ((S.tends_error false).sub S.tends_adjustment).eventually
    (ge_mem_nhds (show 0 - P.correction v κ S.β < ε - P.correction v κ S.β by linarith))
  filter_upwards [S.eventually_ok,he] with t ht he
  refine ⟨ht,fun {L} R => ?_⟩
  rw [sub_eq_iff_eq_add.mp R.adjustment_eq]
  change S.error t false - S.adjustment t ≤ ε - P.correction v κ S.β at he
  rw [add_comm _ R.backing,add_assoc]
  exact add_le_add le_rfl (by rw [← map_add,const_le]; linarith)

#print axioms eventually_settled
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
