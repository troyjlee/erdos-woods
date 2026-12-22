import SpectralIntervalGauge
import SelectedTraceKernel

/-!
# Logarithmic pivots in each order on the signed axis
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

def directed (i j : D) :=
  if j < i then log (J.ratio (J.b i) j)
  else if i < j then -log (J.ratio (J.b i) j) else 0

omit [Fintype D] in
theorem log_residue (s : Finset D) (i : D) :
    log (J.residue s i) = log (J.mass i) +
      ∑ j ∈ s.erase i, log (J.ratio (J.b i) j) := by
  have h (j : D) (hj : j ∈ s.erase i) : J.ratio (J.b i) j ≠ 0 :=
    (J.ratio_pos (ne_of_mem_erase hj).symm).ne'
  rw [residue,log_mul (J.positive _).ne' (prod_ne_zero_iff.mpr h),log_prod h]

theorem log_T (i : D) :
    2 * log (J.T i i) = log (J.mass i) + ∑ j, J.directed i j := by
  rw [T,of_apply,diagonal,log_div (J.res_pos _ _).ne'
    (sqrt_pos.mpr (J.res_pos _ _)).ne',log_sqrt (J.res_pos _ _).le,
    log_residue,log_residue,erase_eq_of_notMem (show i ∉ before i by simp)]
  have hs : (univ : Finset D).erase i = univ.filter fun j => j ≠ i := by ext; simp
  rw [before,hs,sum_filter,sum_filter]
  suffices 2 * (∑ j, if j < i then log (J.ratio (J.b i) j) else 0) -
      (∑ j, if j ≠ i then log (J.ratio (J.b i) j) else 0) = ∑ j, J.directed i j by
    linarith only [this]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [directed,h,h.not_gt,h.ne']
  · simp [directed]
  · simp [directed,h,h.ne]; ring

def term (i j : D) :=
  J.b i * J.directed i j - J.a i * J.reflect.directed (toDual i) (toDual j)

def payment (i : D) :=
  J.b i * log (J.T i i) - J.a i * log (J.reflect.T (toDual i) (toDual i))

theorem pay (i : D) :
    2 * J.payment i = entropy (J.mass i) + ∑ j, J.term i j := by
  have hl : 2 * log (J.reflect.T (toDual i) (toDual i)) =
      log (J.mass i) + ∑ j : D, J.reflect.directed (toDual i) (toDual j) := by
    rw [J.reflect.log_T,J.reflect_mass]
    exact congrArg (_ + ·) (Fintype.sum_equiv ofDual _ _ fun _ => rfl)
  simp only [payment,term,sum_sub_distrib,←mul_sum]
  rw [mul_sub,mul_left_comm 2 (J.b i),mul_left_comm 2 (J.a i),J.log_T,hl]
  unfold entropy mass
  ring

theorem factor_paid (h : Compatible u band) (ha : ∀ i, J.a i =
    if u.neg i then -(band i).lo⁻¹ else (band i).hi⁻¹)
    (hb : ∀ i, J.b i = if u.neg i then -(band i).hi⁻¹ else (band i).lo⁻¹) :
    (J.gauge u h).factor = ∑ i, J.payment i := by
  refine sum_congr rfl fun i _ => ?_
  rw [J.log_lower,J.log_upper,payment,ha,hb]
  cases hi : u.neg i <;> simp [factor] <;> ring

#print axioms pay
#print axioms factor_paid
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
