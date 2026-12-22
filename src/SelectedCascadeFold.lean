import SelectedCascadeLanding

/-!
# Folding a signal and its noises onto one input

We collect coefficients before setting up the power trial. The sensor
calculation accepts coincident input variables when their prescribed
absolute values agree.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice Filter Topology

namespace Beam
variable {K A S J X : Type} [Field K] [NumberField K] [Field A] [Fintype S]
  {e : K →+* A} {P : Gauss.System e} {ι : S → Type} [∀ s, Fintype (ι s)]

namespace Fold

variable (R : Rig A X ι) (f : ∀ s, ι s → ι s)

def rig : Rig A X ι := { R with
  coeff := fun s j x => ∑ i ∈ univ.filter (fun i => f s i = j), R.coeff s i x
  integral := fun s _j x => IsIntegral.sum _ (fun i _ => R.integral s i x) }

omit [Fintype S] in
theorem typed {I : S → Sector} (h : R.Typed I) : (rig R f).Typed I := by
  intro s j x y hr
  exact sum_congr rfl (fun i _ => h s i hr)

variable {B : Type} [Field B] (σ : A →+* B) (z : ∀ s, ι s → B)

omit [Fintype S] in
theorem signal (s : S) : (rig R f).signal σ z s =
    R.signal σ (fun s i => z s (f s i)) s := by
  funext x
  simp only [rig,Rig.signal,map_sum,mul_sum,sum_filter]
  rw [sum_comm]
  simp [apply_ite σ,mul_ite]

theorem cost [Finite X] [Nonempty X] (p : PriceAt B) :
    (rig R f).cost p σ z = R.cost p σ (fun s i => z s (f s i)) := by
  simp only [Rig.cost,Rig.charge,Rig.body,Rig.leg,signal]
  rfl

end Fold
end Beam
end ErdosWoods.Comparison.Orders.Cascade
