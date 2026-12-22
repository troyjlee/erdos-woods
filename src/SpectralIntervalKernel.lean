import SpectralIntervalPivots

/-!
# The two triangular factors recover the full reciprocal kernel

Combining the two ordered terms for a pair yields the endpoint
rectangle, including the cancellation of the diagonal terms.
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

def kernel (a b c d : ℝ) := rect (fun x y => entropy |x-y|) a b c d

theorem kernel_swap (a b c d : ℝ) : kernel a b c d = kernel c d a b := by
  simp only [kernel,rect]
  rw [abs_sub_comm b d,abs_sub_comm b c,abs_sub_comm a d,abs_sub_comm a c]
  ring

theorem kernel_self {a b : ℝ} (h : a < b) :
    kernel a b a b = -2 * entropy (b-a) := by
  simp [kernel,rect,abs_of_pos (sub_pos.mpr h),abs_of_neg (sub_neg.mpr h),
    neg_sub,show entropy 0 = 0 by simp [entropy]]
  ring

theorem kernel_right {a b c d : ℝ} (h : a < b) (h' : b < c) (h'' : c < d) :
    kernel a b c d =
      entropy (d-b) - entropy (c-b) - entropy (d-a) + entropy (c-a) := by
  simp only [kernel,rect,abs_of_neg (sub_neg.mpr h'),abs_of_neg (sub_neg.mpr (h.trans h')),
    abs_of_neg (sub_neg.mpr (h'.trans h'')),abs_of_neg (sub_neg.mpr ((h.trans h').trans h'')),
    neg_sub]

omit [Fintype D] in
theorem term_pair (h : i < j) :
    J.term i j + J.term j i = -kernel (J.a i) (J.b i) (J.a j) (J.b j) := by
  have ha := (J.pos i).trans (J.apart h)
  have hb := J.increasing h
  have hc := J.apart h
  have hd := ha.trans (J.pos j)
  simp only [term,directed,h,h.not_gt,ite_true,ite_false,toDual_lt_toDual]
  change J.b i * -log ((J.b i-J.a j)/(J.b i-J.b j)) -
      J.a i * log ((-J.a i - -J.b j)/(-J.a i - -J.a j)) +
      (J.b j * log ((J.b j-J.a i)/(J.b j-J.b i)) -
      J.a j * -log ((-J.a j - -J.b i)/(-J.a j - -J.a i))) = _
  simp only [neg_sub_neg]
  rw [show (J.b i-J.a j)/(J.b i-J.b j) = (J.a j-J.b i)/(J.b j-J.b i) by
        rw [←neg_div_neg_eq,neg_sub,neg_sub],
      show (J.b i-J.a j)/(J.a i-J.a j) = (J.a j-J.b i)/(J.a j-J.a i) by
        rw [←neg_div_neg_eq,neg_sub,neg_sub]]
  rw [log_div (sub_pos.mpr hc).ne' (sub_pos.mpr hb).ne',
    log_div (sub_pos.mpr hd).ne' (sub_pos.mpr ha).ne',
    log_div (sub_pos.mpr hd).ne' (sub_pos.mpr hb).ne',
    log_div (sub_pos.mpr hc).ne' (sub_pos.mpr ha).ne',
    kernel_right (J.pos i) hc (J.pos j)]
  unfold entropy
  ring

omit [Fintype D] in
theorem term_all (i j : D) :
    J.term i j + J.term j i =
      -kernel (J.a i) (J.b i) (J.a j) (J.b j) -
        (if i = j then 2 * entropy (J.mass i) else 0) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,sub_zero,J.term_pair h]
  · simp [term,directed,kernel_self (J.pos i),mass]
  · rw [ite_eq_right h.ne',sub_zero,kernel_swap,add_comm,J.term_pair h]

theorem sum_payment :
    (∑ i, J.payment i) = -(∑ i, ∑ j, kernel (J.a i) (J.b i) (J.a j) (J.b j)) / 4 := by
  have h := sum_congr (s₁:=univ) rfl fun i _ => J.pay i
  have hh := sum_congr (s₁:=univ) rfl fun i _ =>
    sum_congr (s₁:=univ) rfl fun j _ => J.term_all i j
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,←mul_sum,
    sum_ite_eq,mem_univ,ite_true] at h hh
  rw [sum_comm (f:=fun i j => J.term j i)] at hh
  linarith only [h,hh]

#print axioms sum_payment
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
