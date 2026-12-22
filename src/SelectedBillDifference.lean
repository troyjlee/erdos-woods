import SelectedBillCenter
import SelectedNullCalculus

/-!
# Off-support decay of both reciprocal kernels

A two-variable increment with separated arguments is controlled by the
product of the two widths. This estimate is uniform in all refinements
of the outer layout.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Charges
open Trace Haar


theorem entropy_rectangle {a b c d L : ℝ} (hab : a < b) (hcd : c < d)
    (hL : 0 < L) (hl : 1/L ≤ a+c) :
    |entropy (b+d) - entropy (b+c) - (entropy (a+d) - entropy (a+c))| ≤ L*(b-a)*(d-c) := by
  let f := fun x => entropy (x+d) - entropy (x+c)
  let g := fun x => log (x+d) - log (x+c)
  have hpos : 0 < 1/L := by positivity
  have hc : Continuous entropy := Real.continuous_mul_log
  have hd (x : ℝ) (hx : x ∈ Set.Ioo a b) (_ : x ∉ (∅ : Finset ℝ)) : HasDerivAt f (g x) x := by
    have h₁ := (Null.entropy_deriv (show x+d ≠ 0 by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const d)
    have h₂ := (Null.entropy_deriv (show x+c ≠ 0 by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const c)
    exact (h₁.sub h₂).congr_deriv (by unfold g;ring)
  obtain ⟨x,hx,_,he⟩ := Null.finite_slope f g ∅ hab (by unfold f;fun_prop) hd
  have ha : 0 < x+c := by linarith [hx.1]
  have hb : x+c < x+d := by linarith
  have hg : |g x| ≤ L*(d-c) := by
    unfold g
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hb.le)),← log_div (ha.trans hb).ne' ha.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (ha.trans hb) ha)).trans ?_
    have hle : 1/(x+c) ≤ L := (one_div_le_one_div_of_le hpos
      (show 1/L ≤ x+c by linarith [hx.1])).trans (by rw [one_div_one_div])
    convert mul_le_mul_of_nonneg_right hle (sub_pos.mpr hcd).le using 1
    field_simp
    ring
  refine he.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hg (sub_pos.mpr hab).le

theorem kernel_bound {a b c d L : ℝ} (hab : a < b) (hcd : c < d) (hc : 0 < c)
    (hL : 0 < L) (hl : 1/L ≤ a-d) :
    |rect directAt a b c d| + |rect reflectAt a b c d| ≤ L*(b-a)*(d-c) := by
  have h : d < a := sub_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have he (x y : ℝ) (h : y < x) :
      directAt x y = (-2*G*y+entropy (x+ -y)+2*entropy y)/4 := by
    rw [directAt,min_eq_right h.le,abs_of_pos (sub_pos.mpr h),sub_eq_add_neg]
  have hd : rect directAt a b c d =
      -(entropy (b+ -c) - entropy (b+ -d) -
         (entropy (a+ -c) - entropy (a+ -d)))/4 := by
    rw [rect,he _ _ (h.trans hab),he _ _ (hcd.trans (h.trans hab)),
      he _ _ h,he _ _ (hcd.trans h)]
    ring
  have hr : rect reflectAt a b c d =
      -(entropy (b+d)-entropy (b+c)-(entropy (a+d)-entropy (a+c)))/4 := by
    unfold rect reflectAt
    ring
  have h₁ := entropy_rectangle hab (neg_lt_neg hcd) hL (by linarith)
  rw [neg_sub_neg] at h₁
  have h₂ := entropy_rectangle hab hcd hL (by linarith)
  simp only [hd,hr,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [abs_nonneg (entropy (b+d)-entropy (b+c)-(entropy (a+d)-entropy (a+c)))]

#print axioms kernel_bound
end Charges
end ErdosWoods.Comparison.Orders.Radicals
