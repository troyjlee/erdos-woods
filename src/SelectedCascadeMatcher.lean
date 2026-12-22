import SelectedCascadeProgramRack
/-! An exact cold realization criterion, allowing a common clearing denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


namespace Plot
variable {C : Plot S T Δ}
namespace Installed
variable (I : Installed C R)

theorem outlet (hs : Tiny L I.δ (1-C.W))
    (u : Scalars L) (hu : Tiny L u 0) (b : D → Batch R)
    (hb : ∀ d : Δ, b d = constant R u *
      I.table.output (board P Δ) I.vars I.turn (letters R Δ) I.y d)
    (ho : ∀ d, d ∉ Δ → b d = R.sensed d) :
    ∃ Q : (I.rack hs).Outlet, ∀ m d x, b d m x = R.gauge d m * Q.x d m x := by
  let x (d : D) := b d / constant R (R.gauge d)
  have hx (d m y) : b d m y = R.gauge d m * x d m y :=
    (mul_div_cancel₀ _ (R.gauge_ne d m)).symm
  refine ⟨⟨x,?_,?_⟩,fun m d y => hx d m y⟩
  · intro d
    have h : x d = I.emitted u d := by
      ext m y
      exact mul_left_cancel₀ (R.gauge_ne d m)
        ((hx d m y).symm.trans (congrFun (congrFun ((hb d).trans (I.scale u d).symm) m) y))
    rw [h]
    exact I.relay_head hs hu d
  intro d hd k
  funext y
  apply mul_left_cancel₀ (R.gauge_ne d k.1)
  exact (hx d k.1 y).symm.trans ((congrFun (congrFun (ho d hd) k.1) y).trans
    (R.scaled d k y).symm)

#print axioms outlet
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
