import SelectedCascadeJointPayment
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-! A single pricing system realizing the simultaneous literal matrix rule. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


theorem exists_literal (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ P : WindowPrice.System K, LiteralRule P := by
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S,hS,hv⟩ := arena (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  obtain ⟨P,hC,hW⟩ := keep Z v.val (Z.sheet hv sensorFormula)
  refine ⟨P,?_⟩
  intro X _ _ A J _ B κ hk t ht V hc
  obtain ⟨E,_,Q,hQ⟩ := Mux.exists_match t ht
  dsimp only
  rw [hC,hW,add_assoc]
  exact Pack.payment B Q hk Z sensorFormula hS v.val V hQ hc

#print axioms exists_literal
end ErdosWoods.Comparison.Orders.Cascade
