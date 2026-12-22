import SpectralTrialWeight

/-! Normalize a common pointwise marker estimate over all three trial choices. -/
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Trial
open Finset NumberField OAI.NumberTheory.Beal WindowPrice
open scoped Classical BigOperators
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {K : Type} [Field K] [NumberField K]
    {S B J : Type} [Fintype S] [Fintype B] [Fintype J]
    [Nonempty S] [Nonempty B] [Nonempty J]
    {m : ℝ} (F : S × B × J → Trial K)
    (hF : ∀ i, (F i).factor = weight S B J m)
    (hm : 0 < m)

include hF hm

theorem cost_bound {c : ℝ} {P : WindowPrice.System K}
    (h : ∀ i, ∃ z, Allowance P (F i).bench.κ (F i).bench.T z ∧
        z + (F i).bench.κ * (F i).reserve.enlarged.fee ≤ m * c) :
    ∃ price, (∀ i ∈ univ, Allowance P (F i).bench.κ (F i).bench.T (price i)) ∧
        outlay univ F price ≤ c := by
  choose z hz hb using h
  refine ⟨z,fun i _ => hz i,?_⟩
  rw [uniform_outlay F hF]
  refine expect_le univ_nonempty fun s _ => expect_le univ_nonempty fun b _ =>
    expect_le univ_nonempty fun j _ => (div_le_iff₀ hm).mpr ?_
  rw [mul_comm c m]
  exact hb (s,b,j)

#print axioms cost_bound
end ErdosWoods.Comparison.Orders.Discount.Trial
