import SpectralMachineFlag

/-!
# Separate the original slate, prefix extras, and difference tests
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

def basal := ∑ i, Jet.extra (c:=M.cut) (M.typed i) 0 (M.d i)

def prefixExtra := ∑ i, Jet.extra (c:=M.cut) (M.typed i) M.modulus M.prefixDepth

def priorTest := M.fixed + M.old + prefixExtra M

omit [Fintype X] [Nonempty X] [NumberField K] in
theorem machine_T : M.T = basal M + differences M + priorTest M := by
  simp only [Machine.T,Machine.common,sum_add_distrib,priorTest,basal,differences,prefixExtra]
  ac_rfl

omit [Fintype X] [Nonempty X] in
theorem machine_start :
    M.T + M.Y.direct 0 = (basal M + (differences M + M.Y.direct 0)) + priorTest M := by
  rw [machine_T]
  ac_rfl

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
theorem prior_read (ha : (prefixExtra M).read L ≤ (M.fixed + M.old).read L) :
    (priorTest M).read L = (M.fixed + M.old).read L := by
  rw [priorTest,Test.read_add,sup_eq_left.mpr ha]

#print axioms machine_start
#print axioms prior_read

end ErdosWoods.Comparison.Orders.Tree.Polar
