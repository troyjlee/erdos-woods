import OAI.NumberTheory.Beal.WindowProtocol.Main
import SelectedCascadeFrame
import SelectedCascadeFinalFee
/-! The full literal comparison is obtained from the single common system. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)


variable [Finite X] [Nonempty X] [Fintype J] [Fintype E] [IsGalois ℚ K]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  [Bose] [Costs] [Profiles] [UnivBose] [Degree.PenaltyTheory]

theorem payment (hf : SensorFormula) (hs : Core S)
    (v₀ : FinPlace K) (V : Finset (FinPlace K)) {t : Test K A} (hQ : Q.Match t)
    (hc : ((∑ j, (B j).test hk) + t).Covered V) :
    let T := (∑ j, (B j).test hk) + t
    let P := Pool.frame Z v₀
    (∑ v ∈ V, v.place.weight * (P.C.cost T - (P.W v κ).cost T)) ≤
      P.C.cost (T.discount κ) - P.C.cost T + ((∑ j, (B j).fee) + κ * t.fee) := by
  have hm := joined B Q hk hQ
  apply Average.settle (mount B Q hk) Z v₀ (Z.sheet (valid hs) hf) hm V hk
    (fun n => fee B Q hk n) (fee_tendsto B Q hk hQ)
  intro n g
  change _ ≤ _ + total B Q hk g n * _
  rw [←fee_eq]
  exact Carriers.matrix Z hf hs (complete B Q hk g n) v₀ V
    (fun i => hm.win _ hc i.1) (fit B Q hk g n) (Nat.succ_pos _) hk

#print axioms payment
end Pack
end ErdosWoods.Comparison.Orders.Cascade
