import SpectralIntervalKernel

/-!
# Moving the reference gaps without changing the window widths

For endpoints displaced by a nondecreasing vector, the pivot sum
weighted at the original endpoints dominates the pivot sum at the
displaced endpoints. The pairwise difference is a nonnegative
logarithm times a gap increment.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

open OrderDual OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
variable (u : Signs D) {band : D → Band}

open Trace

def slope (i j : D) :=
  J.directed i j - J.reflect.directed (toDual i) (toDual j)

omit [Fintype D] in
theorem slope_pair (h : i < j) :
    J.slope j i = -J.slope i j ∧ 0 ≤ J.slope i j := by
  have ha := (J.pos i).trans (J.apart h)
  have hb := J.increasing h
  have hc := J.apart h
  have hd := ha.trans (J.pos j)
  have he : (J.b j-J.a i)*(J.a j-J.b i) ≤ (J.b j-J.b i)*(J.a j-J.a i) := by
    linear_combination (mul_nonneg (sub_nonneg.mpr (J.pos i).le) (sub_nonneg.mpr (J.pos j).le))
  have hl := log_le_log (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hc)) he
  rw [log_mul (sub_pos.mpr hd).ne' (sub_pos.mpr hc).ne',
    log_mul (sub_pos.mpr hb).ne' (sub_pos.mpr ha).ne'] at hl
  simp only [slope,directed,h,h.not_gt,ite_true,ite_false,toDual_lt_toDual]
  change log ((J.b j-J.a i)/(J.b j-J.b i)) -
      -log ((-J.a j - -J.b i)/(-J.a j - -J.a i)) =
      -(-log ((J.b i-J.a j)/(J.b i-J.b j)) -
      log ((-J.a i - -J.b j)/(-J.a i - -J.a j))) ∧
      0 ≤ -log ((J.b i-J.a j)/(J.b i-J.b j)) -
      log ((-J.a i - -J.b j)/(-J.a i - -J.a j))
  simp only [neg_sub_neg]
  rw [show (J.b i-J.a j)/(J.b i-J.b j) = (J.a j-J.b i)/(J.b j-J.b i) by
        rw [←neg_div_neg_eq,neg_sub,neg_sub],
      show (J.b i-J.a j)/(J.a i-J.a j) = (J.a j-J.b i)/(J.a j-J.a i) by
        rw [←neg_div_neg_eq,neg_sub,neg_sub]]
  rw [log_div (sub_pos.mpr hc).ne' (sub_pos.mpr hb).ne',
    log_div (sub_pos.mpr hd).ne' (sub_pos.mpr ha).ne',
    log_div (sub_pos.mpr hd).ne' (sub_pos.mpr hb).ne',
    log_div (sub_pos.mpr hc).ne' (sub_pos.mpr ha).ne']
  constructor <;> linarith only [hl]

omit [Fintype D] in
theorem slope_le {w : D → ℝ} (hw : Monotone w) (i j : D) :
    w i * J.slope i j + w j * J.slope j i ≤ 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨he,hp⟩ := J.slope_pair h
    rw [he,mul_neg,←sub_eq_add_neg,←sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw h.le)) hp
  · simp [slope,directed]
  · obtain ⟨he,hp⟩ := J.slope_pair h
    rw [he,mul_neg,add_comm,←sub_eq_add_neg,←sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw h.le)) hp

theorem slope_sum (i : D) :
    ∑ j, J.slope i j = 2 * (log (J.T i i) - log (J.reflect.T (toDual i) (toDual i))) := by
  simp only [slope,sum_sub_distrib,mul_sub,J.log_T,J.reflect.log_T,J.reflect_mass]
  have e := Fintype.sum_equiv toDual
    (fun j : D => J.reflect.directed (toDual i) (toDual j))
    (J.reflect.directed (toDual i)) (fun _ => rfl)
  rw [e]
  ring

theorem slide {w : D → ℝ} (hw : Monotone w) :
    (∑ i, J.payment i) ≤ ∑ i, ((J.b i - w i) * log (J.T i i) -
      (J.a i - w i) * log (J.reflect.T (toDual i) (toDual i))) := by
  have h := sum_nonpos (s:=univ) fun i _ => sum_nonpos (s:=univ) fun j _ => J.slope_le hw i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f:=fun i j => w j * J.slope j i)] at h
  simp only [←mul_sum,J.slope_sum] at h
  simp only [payment,sub_mul,sum_sub_distrib,mul_sub,mul_left_comm (w _) 2,←mul_sum] at h ⊢
  linarith only [h]

#print axioms slide
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
