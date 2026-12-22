import SpectralBenchPrice
import OrdersSynthesis

/-!
# Filtered comparison with a different joint allowance at each prefix level
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Finset NumberField Discount Discount.Trial
open scoped Classical

attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {K : Type} [Field K] [NumberField K] {I U V : Type*}

namespace Discount.Trial
variable {Λ : Type} (L : Finset Λ) (F : Λ → Trial K) (price : Λ → ℝ)

def outlay :=
  ∑ i ∈ L, (F i).factor * (price i + (F i).bench.κ * (F i).reserve.enlarged.fee)

theorem joint_average [IsGalois ℚ K] (P : WindowPrice.System K)
    (ha : ∀ i ∈ L, Allowance P (F i).bench.κ (F i).bench.T (price i)) :
    avg L F paid + avg L F (fun U => U.reserve.common) ≤
      avg L F (fun U => U.prior P.C) + avg L F (fun U => U.reserve.growth P.C) +
      avg L F (fun U => U.reserve.increment P.C) + avg L F (fun U => U.pure P.C) +
      outlay L F price := by
  unfold avg outlay
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  simpa only [mul_add,paid,prior,pure] using mul_le_mul_of_nonneg_left
    ((F i).reserve.priced_balance P (F i).checked (ha i hi) (F i).total) (F i).nonneg

end Discount.Trial

structure JointCalibration (b : Bundle I U) (P : WindowPrice.System K) (δ : ℝ) where
  Λ : Type
  levels : Finset Λ
  run : Λ → Trial K
  price : Λ → ℝ
  allowed : ∀ i ∈ levels, Allowance P (run i).bench.κ (run i).bench.T (price i)
  /-- Mass times mean log-width, before subtracting prefixes. -/
  width : ℝ
  /-- Old-band, leaf-contact, and prefix terms. -/
  prefixes : ℝ
  /-- Sum of pivot deductions in the pure tap test. -/
  deductions : ℝ
  /-- Increase of the graph widths when realizing an arbitrary metric. -/
  scaling : ℝ
  prior : avg levels run (fun X => X.prior P.C) ≤ δ
  extension : avg levels run (fun X => X.reserve.growth P.C) ≤ δ
  discount : avg levels run (fun X => X.pure P.C) ≤
    -width + scaling + b.base - b.correction + (∑ h ∈ b.scalars, (b.scalar h).product) + δ
  mixed : avg levels run (fun X => X.reserve.increment P.C) ≤ deductions + b.flag + δ
  markers : outlay levels run price ≤
    width + prefixes + (∑ i ∈ b.packets, b.leaves i) + δ
  saving : prefixes ≤ avg levels run paid + δ
  portal : b.lhs + deductions + scaling - b.det - b.frame +
      (∑ i ∈ b.packets, (b.order i).product) - (∑ i ∈ b.packets, (b.order i).contact) ≤
    avg levels run (fun X => X.reserve.common) + δ

theorem JointCalibration.filtered [IsGalois ℚ K] {b : Bundle I U} {P : WindowPrice.System K} {δ : ℝ}
    (R : JointCalibration b P δ) : b.lhs ≤ b.rhs + 7 * δ := by
  have h := Trial.joint_average R.levels R.run R.price P R.allowed
  unfold Bundle.rhs
  simp only [sum_add_distrib,sum_sub_distrib]
  linarith only [h, R.prior, R.extension, R.discount, R.mixed, R.markers, R.saving, R.portal]

theorem joint_filtered [IsGalois ℚ K] {b : Bundle I U} {P : WindowPrice.System K}
    (h : ∀ δ : ℝ, 0 < δ → Nonempty (JointCalibration b P δ)) :
    b.lhs ≤ b.rhs := by
  by_contra! hh
  obtain ⟨R⟩ := h ((b.lhs-b.rhs)/8) (by linarith)
  linarith only [R.filtered,hh]

#print axioms joint_filtered
end ErdosWoods.Comparison.Orders
