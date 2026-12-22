import SpectralLengthLimit
import SpectralBalance

/-!
# Recovering the portal deduction and the symmetric volume in the sampling limit
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Haar (sample Division)
variable (t₀ : Index P.plan.process.grade → ℝ) (S : Finset ℕ)
local notation "q₀" => Row.ratio y j

def scalarAt (Q : Prism v.resPrime E) (x : ℝ) :=
  ∑ l, interaction Q (enumerate v F (Function.curry (P.residual l)) x)

def localAmount (v : FinPlace E) (t₀ : Index P.plan.process.grade → ℝ) (w : ℕ) :=
  let Y := F.refineAt q₀ v w
  Y.estimate (P.proceeds v (r.paired v) t₀ (1 + Haar.tol w)) -
    Y.estimate (P.scalarAt v (r.paired v).Q)

theorem local_amount_limit (h : F.Follows (V.trace F) L H N f) :
    Tendsto (P.localAmount v t₀) atTop
      (𝓝 (r.gridLimitAt v F (V.trace F) (2*m) L H N f -
        Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2 *
          (Fintype.card Gal(E/ℚ) * (flagRate q₀ v.resPrime.val / 2) * Null.length (L*H*N) f)
        + P.deducted t₀)) := by
  let h₁ := r.grid_sampled_limit v F (r.paired v) (V.trace F) (2*m) h
  let h₂ := (grid_displacement_limit v F (V.trace F) q₀ h).const_mul
    (Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2)
  have h₃ := tendsto_finsetSum (univ : Finset (Index P.plan.process.grade)) (fun i _ =>
    priced_length_limit v F q₀ (Function.curry (P.blockOrders i)) (t₀ i))
  refine ((h₁.sub h₂).add h₃).congr fun w => ?_
  unfold localAmount proceeds scalarAt sampledAt
  simp only [Division.estimate_add,Division.estimate_sub,Division.estimate_scale,
    Division.estimate_sum]
  ring

def weightCount (E : Type) [Field E] [NumberField E] (S : Finset ℕ) :=
  ∑ v ∈ points E S, v.place.weight

theorem total_amount_limit (h : F.Follows (V.trace F) L H N f) :
    Tendsto (fun w => ∑ v ∈ points E S, v.place.weight * P.localAmount v t₀ w) atTop
      (𝓝 (r.gridVolume F (V.trace F) (2*m) S L H N f + weightCount E S * P.deducted t₀)) := by
  have ht := tendsto_finsetSum (points E S) fun v _ => (P.local_amount_limit v t₀ h).const_mul
    v.place.weight
  simpa only [gridVolume,gridExactSum,gridShift,weightCount,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,add_mul,sub_mul,sum_mul,mul_sum,mul_left_comm] using ht

#print axioms total_amount_limit


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
