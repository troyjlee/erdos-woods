import SpectralTrialChanges

/-!
# Capacity of the reserve quotient and averaging the initial depth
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

open Real Module
open scoped BigOperators
variable {e : ℕ} [NeZero e]

omit [Fintype α] [Fintype m] in
theorem operands_log (K γ r : Type) [Field K] [NumberField K] [Fintype γ] [Fintype r]
    (e : ℕ) [NeZero e] :
    log (Nat.card (Jet.Operands K γ r e)) =
      Fintype.card (γ ⊕ r) * (finrank ℚ K * log e) := by
  rw [Jet.Operands,Nat.card_prod,Nat.card_fun,Nat.card_fun,←pow_add,ModO.card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.cast_pow,log_pow,Nat.cast_pow,
    log_pow,Fintype.card_sum]

theorem depth_average [Nonempty α] (C D w : ℝ) (d : α → ℝ) (r : Type) [Fintype r] :
    (∑ i : α × m, C * (w - d i.1) * (Fintype.card r * D)) =
      C * Fintype.card (α × r) * Fintype.card m * (w - 𝔼 a, d a) * D := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Fintype.expect_eq_sum_div_card]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum,←sum_mul,sum_sub_distrib]
  have h : (Fintype.card α:ℝ) ≠ 0 := by positivity
  field_simp

#print axioms operands_log
#print axioms depth_average

end ErdosWoods.Comparison.Orders.Tree.Polar
