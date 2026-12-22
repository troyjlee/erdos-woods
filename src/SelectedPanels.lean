import SelectedCuts
import OrdersScaled

/-!
# The panel interface for the absolute arithmetic test
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {P : Prism v.resPrime K} {C : Finset ℝ}

/-- A panel uses its own band as its label. The offset list may use
extra cuts unrelated to the main packet. -/
def Division.testPanels (R : Division (base v.resPrime) C)
    (D : Band → Slot v.resPrime K → Pairing P.R)
    (hd : ∀ I ∈ R.parts, ∀ i, P.ev i (D I i).det ≠ 0)
    (main offset : Band → List (Slot v.resPrime K)) :
    Jet.Panels (v:=v) P Band where
  parts := R.parts
  base := base v.resPrime
  period := period v.resPrime
  band I := I
  under := R.under
  apart := R.apart
  matrix := D
  det := hd
  main := main
  offset := offset

end ErdosWoods.Comparison.Orders.Haar
