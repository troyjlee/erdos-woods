import SpectralInvertiblePosts
import SpectralOrderedStack

/-!
# Join two base observations and the mixed flag on their sum
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}
  (M : Machine K A (α × m) γ N)

def interleaved (M₀ M₁ M₂ : Machine K A (α × m) γ N) (flags : Test K A) :=
  basal M₀ + (basal M₁ + priorTest M₁) + (differences M₂ + flags)

omit [Fintype X] [Nonempty X] [NumberField K] in
theorem interleaved_add (M₁ M₂ : Machine K A (α × m) γ N) (flags : Test K A) :
    interleaved M M₁ M₂ flags + priorTest M =
      (basal M + priorTest M) + (basal M₁ + priorTest M₁) + (differences M₂ + flags) := by
  unfold interleaved
  ac_rfl

#print axioms interleaved_add

end ErdosWoods.Comparison.Orders.Tree.Polar
