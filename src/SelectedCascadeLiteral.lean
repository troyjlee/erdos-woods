import SelectedCascadeBlock
import OAI.NumberTheory.Beal.WindowPrice.Reduce

/-!
# Simultaneous comparison before the reduction of taps
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


def LiteralRule {K : Type} [Field K] [NumberField K] (P : WindowPrice.System K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] (B : J → Block K A) {κ : ℝ} (hk : 0 < κ)
    (E : Test K A), E.Literal → ∀ {V : Finset (FinPlace K)},
    ((∑ j, (B j).test hk) + E).Covered V →
      let T := ∑ j, (B j).test hk
      ∑ v ∈ V, v.place.weight * (P.C.cost (T + E) - (P.W v κ).cost (T + E)) ≤
        P.C.cost ((T + E).discount κ) - P.C.cost (T + E) + (∑ j, (B j).fee) + κ * E.fee

end ErdosWoods.Comparison.Orders.Cascade
