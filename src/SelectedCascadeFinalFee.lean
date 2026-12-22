import SelectedCascadeFading
/-! The normalized grid fee and its limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) (n : ℕ)


open Filter Topology
variable [Finite X] [Nonempty X]

def fee :=
  (∑ j, (B j).fee) + κ * (ends B Q hk n + Q.gridFee n)

theorem fee_eq :
    κ * invoice (complete B Q hk g n) = total B Q hk g n * fee B Q hk n := by
  rw [meanInvoice,edgeCost,restCost,fee]
  ring

theorem fee_tendsto {t : Test K A} (hQ : Q.Match t) :
    Tendsto (fun n => fee B Q hk n) atTop (𝓝 ((∑ j, (B j).fee) + κ * t.fee)) := by
  have h := (ends_limit B Q hk).add (Match.limit_gridFee Q hQ)
  rw [zero_add] at h
  exact (h.const_mul κ).const_add _

#print axioms fee_tendsto
end Pack
end ErdosWoods.Comparison.Orders.Cascade
