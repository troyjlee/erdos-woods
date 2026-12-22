import SpectralJointSynthesis
import SpectralSampleAverage

/-!
# The uniform trial weights for automorphisms, candidates and prefix lengths
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Trial
open Finset NumberField OAI.NumberTheory.Beal
open scoped Classical BigOperators
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {K : Type} [Field K] [NumberField K]
    {S B J : Type} [Fintype S] [Fintype B] [Fintype J]

def weight (S B J : Type) [Fintype S] [Fintype B] [Fintype J] (m : ℝ) :=
  (Fintype.card S:ℝ)⁻¹ * (Fintype.card B:ℝ)⁻¹ * ((Fintype.card J:ℝ)⁻¹ * m⁻¹)

theorem weight_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ weight S B J m := by
  unfold weight
  positivity

theorem weighted_sum (f : S × B × J → ℝ) (m : ℝ) :
    ∑ i, weight S B J m * f i = 𝔼 s, 𝔼 b, 𝔼 j, f (s,b,j) / m := by
  simp only [weight,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

variable {m : ℝ} (F : S × B × J → Trial K)
    (hF : ∀ i, (F i).factor = weight S B J m)

include hF in
theorem uniform (f : Trial K → ℝ) :
    avg univ F f = 𝔼 s, 𝔼 b, 𝔼 j, f (F (s,b,j)) / m := by
  simp only [avg,hF]
  exact weighted_sum (fun i => f (F i)) m

include hF in
theorem uniform_outlay (price : S × B × J → ℝ) :
    outlay univ F price =
      𝔼 s, 𝔼 b, 𝔼 j, (price (s,b,j) +
        (F (s,b,j)).bench.κ * (F (s,b,j)).reserve.enlarged.fee) / m := by
  simp only [outlay,hF]
  exact weighted_sum (fun i => price i + (F i).bench.κ * (F i).reserve.enlarged.fee) m

#print axioms uniform
#print axioms uniform_outlay
end ErdosWoods.Comparison.Orders.Discount.Trial
