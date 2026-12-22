import SelectedMetric
import OrdersMoments

/-!
# Product formula for a symmetric row pivot

The logarithm in the chart uses both the selected first-row metric and
the determinant. The determinant's total price is zero by the product
formula. The binomial price remains visible until the trace is removed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical


namespace Selected

variable {E : Type*} [Field E] [NumberField E]

def archPivot (z : E) (M : Pairing E) (n : ℕ) (i : Rows n) :=
  (∑ σ : E →+* ℂ, log (√(pivotSq n (chart z σ M) i))) / Module.finrank ℚ E

def finitePivot (M : Pairing E) (n : ℕ) (i : Rows n) (v : FinPlace E) :=
  (2 * (i.val:ℝ) - n) * finiteLog v (M 0) + (n - (i.val:ℝ)) * log (v.abv M.det)

def rowPrice (z : E) (M : Pairing E) (n : ℕ) (i : Rows n) :=
  archPivot z M n i + ∑ᶠ v : FinPlace E, v.place.weight * finitePivot M n i v

variable (M : Pairing E) (n : ℕ) (i : Rows n)

theorem finitePivot_sum :
    ∑ᶠ v : FinPlace E, v.place.weight * finitePivot M n i v =
    (2 * (i.val:ℝ) - n) * finiteHeight (M 0) +
    (n - (i.val:ℝ)) * ∑ᶠ v : FinPlace E, v.place.weight * log (v.abv M.det) := by
  have h : Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * log (v.abv M.det)) :=
    (scalar_support M.det).comp_of_injective (g:=Place.fin) Place.fin_injective
  have h₁ := (finiteTerms (M 0)).mul_right (fun _ => 2 * (i.val:ℝ) - n)
  have h₂ := h.mul_right (fun _ => n - (i.val:ℝ))
  rw [finiteHeight,mul_finsum,mul_finsum]
  refine Eq.trans ?_ (finsum_add_distrib h₁ h₂)
  apply finsum_congr
  intro v
  dsimp only [finitePivot,Pi.mul_apply]
  ring

theorem finitePivot_support :
    Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * finitePivot M n i v) := by
  have h : Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * log (v.abv M.det)) :=
    (scalar_support M.det).comp_of_injective (g:=Place.fin) Place.fin_injective
  have h₁ := (finiteTerms (M 0)).mul_right (fun _ => 2 * (i.val:ℝ) - n)
  have h₂ := h.mul_right (fun _ => n - (i.val:ℝ))
  convert h₁.add h₂ using 1
  funext v
  dsimp only [finitePivot,Pi.add_apply,Pi.mul_apply]
  ring

end Selected

namespace Radicals
open Selected
variable {E : Type*} [Field E] [NumberField E] {t : ℚ} (r : Radicals t E)
  {M : Pairing E} (h : M.det ≠ 0)
include h

theorem archPivot_eq (n : ℕ) (i : Rows n) :
    archPivot r.z M n i =
      (2 * (i.val:ℝ) - n) * archHeight r.z (M 0) +
      (n - (i.val:ℝ)) * (∑ w : InfinitePlace E, (Place.inf w).weight * log (w M.det))
      - log (n.choose i.val)/2 := by
  have e := arch_embedding_sum (fun w : InfinitePlace E =>
    (2 * (i.val:ℝ) - n) * archLog r.z w (M 0) +
    (n - (i.val:ℝ)) * log (w M.det) - log (n.choose i.val)/2)
  simp only [InfinitePlace.apply] at e
  unfold archPivot
  simp_rw [r.chart_log_pivot _ h]
  rw [← e]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,archHeight]
  rw [← sum_mul,Place.sum_weight_inf,one_mul,mul_sum,mul_sum]
  congr 2 <;> apply sum_congr rfl <;> intros <;> ring

theorem rowPrice_eq (n : ℕ) (i : Rows n) :
    rowPrice r.z M n i =
      (2 * (i.val:ℝ) - n) * height r.z (M 0) - log (n.choose i.val)/2 := by
  have pf := Place.product_formula M.det
  rw [Place.finsum_split (scalar_support M.det)] at pf
  change (∑ w : InfinitePlace E, (Place.inf w).weight * log (w M.det)) +
    (∑ᶠ v : FinPlace E, v.place.weight * log (v.abv M.det)) = 0 at pf
  rw [rowPrice,r.archPivot_eq h,finitePivot_sum,height]
  linear_combination ((n:ℝ) - i.val) * pf

end Radicals
end ErdosWoods.Comparison.Orders
