import SpectralBatchPrices
import SpectralReserveCharge

/-!
# The three measured changes entering a trial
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

variable (M₁ M₂ : Machine K A (α × m) γ N)
    (P : System K)

def lowering (y : β → ℝ) :=
  P.C.cost (M.T + M.Y.direct (fun i => y i.2)) - P.C.cost (M.T + M.Y.direct 0)

def combining (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))) :=
  P.C.cost (interleaved M M₁ M₂ (M₂.Y.localTest (fun i => F i.2)) + priorTest M) -
    P.C.cost (M.T + M.Y.direct 0) - P.C.cost (basal M₁ + priorTest M₁)

def extending (e : ℕ) (cost : ℝ) :=
  cost + P.C.cost (basal M + priorTest M) -
    P.C.cost (basal M + priorTest M + tuple M (M.modulus*e) M.prefixDepth)

end ErdosWoods.Comparison.Orders.Tree.Polar
