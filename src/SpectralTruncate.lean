import SpectralMarkedTotal
import SpectralDeterminant

/-!
# Covering the finite support of the determinant and mark heights
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Selected
open NumberField Finset Filter Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {E : Type} [Field E] [NumberField E]

theorem coverPlaces (U : Finset (FinPlace E)) :
    ∀ᶠ B : Finset ℕ in atTop, U ⊆ points E B := by
  filter_upwards [eventually_ge_atTop (U.image fun v => v.resPrime.val)] with B hb
  exact fun v hv => mem_points.mpr (hb (mem_image_of_mem _ hv))

theorem archScalar_sum (a : E) :
    ∀ᶠ B : Finset ℕ in atTop, archScalar a =
      -(∑ v ∈ points E B, v.place.weight * log (v.abv a)) := by
  have hh : Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * log (v.abv a)) :=
    (scalar_support a).comp_of_injective (g:=Place.fin) Place.fin_injective
  filter_upwards [coverPlaces hh.toFinset] with B hb
  rw [archScalar_eq]
  apply congrArg Neg.neg
  apply finsum_eq_sum_of_support_subset
  intro v hv
  exact hb (hh.mem_toFinset.mpr hv)

end ErdosWoods.Comparison.Orders.Selected

namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open ErdosWoods.Comparison.Orders.Symmetric (J rank pivotSq)

open Filter

theorem det_truncate {y : ℕ} {j : Row} (r : Radicals (Row.ratio y j).value E) :
    ∀ᶠ B : Finset ℕ in atTop, ∀ x : Board E F,
      Settings.detTerm r F x =
        ∑ v ∈ points E B, v.place.weight * r.detValue v F (r.cellLabel F x.1 x.2) := by
  refine eventually_all.mpr fun x => ?_
  filter_upwards [archScalar_sum (r.image (r.cls F x)).det] with B hb
  rw [Settings.detTerm,hb,image_determinant,← sum_neg_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by unfold detValue; ring

variable {y : ℕ} {j : Row}

theorem height_truncate (r : Radicals (Row.ratio y j).value E) (s : Size) :
    ∀ᶠ B : Finset ℕ in atTop, (∑ b, r.markHeight s b) = r.archCost s +
      (∑ v ∈ points E B, v.place.weight * r.finitePart v s) := by
  have hall : ∀ᶠ B : Finset ℕ in atTop, ∀ i ∈ s.slots.toFinset, support (r.mark i) ⊆ points E B :=
    (eventually_all_finite (s.slots.toFinset.finite_toSet)).mpr fun i _ => coverPlaces _
  filter_upwards [hall] with B hb
  simp only [markHeight,archCost,finitePart,mul_sum]
  rw [sum_comm (s:=points E B),← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s:=points E B),← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [height,finite_truncate (hb i (List.mem_toFinset.mpr (mem_slots.mp hi).1)),
    add_comm,mul_add,mul_sum,markArchValue]
  rw [add_right_inj]
  exact sum_congr rfl fun _ _ => by ring

#print axioms det_truncate
#print axioms height_truncate
end ErdosWoods.Comparison.Orders.Radicals
