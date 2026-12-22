import SelectedCascadeSite
/-! One-site simulation of deformed markers at the first state. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice
variable {A X D ν : Type} [Field A] [Fintype D] [Fintype X] [Nonempty X]
  {ι : D → Type} (R : Rig A X ι)

namespace Pulse
variable {K : Type} [Field K] [NumberField K] [Finite ν]
  {i : K →+* A} (S : Gauss.System i)
  {T : Trial A ν X} (Q : Deform K T) (d : Shift K ν)
  (U : (K →+* ℂ) → Pulse (Option ν) A X D)

def display (σ : K →+* ℂ) : Body S.cold.lab X :=
  (U σ).signal R S.arena S.cold (d.first σ)

theorem offers {h : ℝ} (hr : ∀ j, R.top j = h) (ht : ∀ j, T.site j = up h)
    (ha : ∀ σ j x, S.cold.av ((U σ).read S.arena (d.first σ) j x) ≤ 1)
    (ho : ∀ σ k, (fun x => S.arena.eval (d.first σ) (Q.entry (InfinitePlace.mk σ) x k)) ∈
      Site.ring S.cold.lab ((U σ).read S.arena (d.first σ))) :
    Q.Offers S d (display R S d U) := by
  intro σ
  refine Site.present R (U σ) S.arena S.cold (d.first σ)
    (fun j => congrArg up (hr j)) (ha σ) ?_ (ho σ)
  intro k l hkl
  exact funext fun j => hkl j (ht j).symm


theorem high_eq [∀ j, Fintype (ι j)] (σ) :
    Beam.high R S (display R S d U σ) =
    S.coldPrice ((U σ).trial R) (d.first σ) := rfl

#print axioms offers
end Pulse
end ErdosWoods.Comparison.Orders.Cascade
