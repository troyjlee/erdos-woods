module

public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.Jets.PrismLift
public import OAI.NumberTheory.Beal.Profile.Rules
import all OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.Main

/-!
# Realizing the chosen arithmetic prism

Keep the given prism when constructing the frame. This lets the
same compatible pair of coefficient prisms supply both the local
volume and the test in the scaled model.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets

public theorem of_lifts [Profiles] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {P : Prism v.resPrime K} (h : P.Lifts) : Available v P := by
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := Build.place Z b h
  exact ⟨_,Build.realized hκ hC⟩

#print axioms of_lifts
end ErdosWoods.Comparison.Orders.Jet
