import SelectedArchiveRates

/-! # The supplementary tuple adds no real-place price -/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice

variable {K : Type} [Field K] [NumberField K] {α m β γ : Type}
  [Fintype α] [Fintype m] [Fintype β] [Fintype γ] {N : β → ℕ}
  {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
  {A : Env X} {R : Env Z}

omit [Nonempty X] [Nonempty Z] in
theorem supplemented_fee (M : Machine K (A.prod R) (α × m) γ N) (e : ℕ) :
    (supplemented M e).fee = M.old.fee := by
  simp only [supplemented,tuple,revenue,basal,priorTest,prefixExtra,Jet.extra,
    map_add,map_sum,M.basic.fee]
  simp [Test.tap]

#print axioms supplemented_fee
end ErdosWoods.Comparison.Orders.Tree.Polar
