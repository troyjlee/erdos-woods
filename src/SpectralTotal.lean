import SpectralTruncate

/-!
# Area sums and the finite determinant correction
-/

set_option autoImplicit false
noncomputable section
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
variable {y : ℕ} {j : Row}

namespace totalOn
variable (f h : Board E F → ℝ)

theorem add : totalOn F (fun x => f x + h x) = totalOn F f + totalOn F h := by
  simp only [totalOn,Layout.average,add_mul,sum_add_distrib]

theorem mul (c : ℝ) : totalOn F (fun x => c * f x) = c * totalOn F f := by
  simp only [totalOn,Layout.average,mul_assoc,mul_sum]

theorem same (u : F.Piece → ℝ) : totalOn (E:=E) F (fun x => u x.2) =
    Fintype.card Gal(E/ℚ) * F.average u := by
  simp [totalOn]

theorem mono (h₁ : ∀ x, f x ≤ h x) : totalOn F f ≤ totalOn F h := by
  refine sum_le_sum fun g _ => sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (h₁ _) i.val.width_pos.le

theorem det (r : Radicals (Row.ratio y j).value E) (t : F.Piece → ℕ) :
    ∀ᶠ B : Finset ℕ in atTop,
      totalOn F (fun x => t x.2 * Settings.detTerm r F x) =
      ∑ v ∈ points E B, v.place.weight * r.detTotal v F t := by
  filter_upwards [r.det_truncate F] with B hb
  simp only [totalOn,Layout.average,detTotal,hb,mul_sum,sum_mul]
  rw [sum_comm (s:=points E B)]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm (s:=points E B)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

end totalOn

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

theorem rows_total [IsGalois ℚ E] (hq : q.Primitive) (hs : 2^s.cut*q.a ≤ q.b) :
    totalOn F (V.archRows r F) =
    J (2*m) * (r.lifts.degree * r.archCost s) +
    (↑(2*m:ℕ):ℝ) * (gram (2*m) + Symmetric.rank (2*m)) *
      (Fintype.card Gal(E/ℚ) * F.average (fun I => V.trace F I)) +
    Symmetric.rank (2*m) * (↑(2*m:ℕ):ℝ)^2 *
      totalOn F (fun x => V.trace F x.2 * detTerm r F x) := by
  rw [← r.marked_total F hq hs,← totalOn.same (E:=E)]
  rw [← totalOn.mul,← totalOn.mul,← totalOn.mul,← totalOn.add,← totalOn.add]
  refine congrArg (totalOn F) (funext fun x => ?_)
  rw [V.archRows_eq]
  ring

#print axioms rows_total
end Settings
end ErdosWoods.Comparison.Orders.Radicals
