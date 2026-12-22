import Orders
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Symmetric power arithmetic

The order list is centered at n t, with common slope a. Exact first and
second moments account for the factors of 1/2 and 1/4 in the gain.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset

def rank (n : ℕ) : ℝ := n + (1:ℝ)
def J (n : ℕ) : ℝ := (n:ℝ) * (n+1) * (n+2) / 6

def q (n : ℕ) (t a : ℝ) (i : ℕ) : ℝ := n*t + ((i:ℝ) - n/2) * a

theorem J_pos {n : ℕ} (h : 0 < n) : 0 < J n := by unfold J; positivity

theorem J_bound (n : ℕ) : rank n * n^2 ≤ 6 * J n := by
  unfold J rank
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

/-- Offset and order of an actual row expressed in natural numbers. -/
theorem order_cast (l t a i : ℕ) (h : a ≤ 2*t) :
    ((l*(2*t-a)+i*a:ℕ) : ℝ) = q (2*l) t a i := by
  unfold q
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem q_rev (n : ℕ) (t a : ℝ) {i : ℕ} (hi : i ≤ n) :
    q n t a (n-i) = q n t (-a) i := by
  unfold q
  rw [Nat.cast_sub hi]
  ring

theorem q_pair (n : ℕ) (t a : ℝ) {i : ℕ} (hi : i ≤ n) :
    q n t a i + q n t a (n-i) = 2*n*t := by
  rw [q_rev _ _ _ hi]
  unfold q
  ring

private theorem affine (n : ℕ) (a b c d : ℝ) :
    ∑ i ∈ range (n+1), (a + b*i) * (c + d*i) =
      (n+1:ℝ) * (a*c + (a*d+b*c)*n/2 + b*d*n*(2*n+1)/6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem covariance (n : ℕ) (t a u b : ℝ) :
    ∑ i ∈ range (n+1), q n t a i * q n u b i =
      rank n * (n*t) * (n*u) + J n / 2 * a*b := by
  refine Eq.trans ?_ ((affine n (n*t - n/2*a) a (n*u - n/2*b) b).trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    unfold q
    ring
  · unfold J rank
    ring

theorem opposite (n : ℕ) (t a u b : ℝ) :
    ∑ i ∈ range (n+1), q n t a i * q n u b (n-i) =
      rank n * (n*t) * (n*u) - J n / 2 * a*b := by
  calc
    _ = ∑ i ∈ range (n+1), q n t a i * q n u (-b) i := by
      refine sum_congr rfl fun i hi => ?_
      rw [q_rev _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by rw [covariance]; ring

theorem square (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), (q n t a i)^2 =
      rank n * (n*t)^2 + J n / 2 * a^2 := by
  simp_rw [sq]
  rw [covariance]
  ring

theorem linear_moment (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), q n t a i * (2*i-n:ℝ) = J n * a := by
  have h := covariance n t a 0 2
  calc
    _ = ∑ i ∈ range (n+1), q n t a i * q n 0 2 i := by
      refine sum_congr rfl fun i _ => ?_
      unfold q
      ring
    _ = _ := by rw [h]; ring

/-- Repeating each diagonal pivot on row i exactly i times. The partner
valuation is z−x because z is the valuation of the determinant. -/
theorem pivot (n : ℕ) (x z : ℝ) :
    ∑ i ∈ range (n+1), (i:ℝ) * (i*x + (n-i:ℝ)*(z-x)) =
      J n * (x-z/2) + rank n * (n/2:ℝ)^2 * z := by
  refine Eq.trans ?_ ((affine n 0 1 (n*(z-x)) (2*x-z)).trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    ring
  · unfold J rank
    ring

/-- An archimedean Gram–Schmidt contribution invariant under reversing
the exponents cancels against the trace term. -/
theorem reversal (n : ℕ) (t a : ℝ) (f : ℕ → ℝ)
    (hf : ∀ i ≤ n, f (n-i) = f i) :
    ∑ i ∈ range (n+1), q n t a i * f i =
      n*t * ∑ i ∈ range (n+1), f i := by
  let g := fun i => q n t a i * f i
  have hr : ∑ i ∈ range (n+1), g i = ∑ i ∈ range (n+1), g (n-i) := by
    refine sum_bij' (fun i _ => n-i) (fun i _ => n-i)
      (fun i _ => mem_range.mpr (by omega)) (fun i _ => mem_range.mpr (by omega))
      (fun i h => ?_) (fun i h => ?_) (fun i h => ?_) <;>
      have := mem_range.mp h
    · omega
    · omega
    · rw [show n - (n-i) = i by omega]
  have e : 2 * ∑ i ∈ range (n+1), g i = 2 * (n*t * ∑ i ∈ range (n+1), f i) := by
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [hr]
    rw [← sum_add_distrib,mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [g,hf i hi',← add_mul,q_pair _ _ _ hi']
    ring
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

theorem binomial_reversal (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), q n t a i * Real.log (n.choose i) =
      n*t * ∑ i ∈ range (n+1), Real.log (n.choose i) :=
  reversal n t a _ (fun _ hi => by rw [Nat.choose_symm hi])

#print axioms pivot
#print axioms binomial_reversal
end ErdosWoods.Comparison.Orders.Symmetric
