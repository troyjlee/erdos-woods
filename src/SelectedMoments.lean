import SelectedProduct

/-!
# Exact cancellation of the binomial part

For any arithmetic progression of row weights, removing its mean
cancels the full binomial term. This leaves the line height times
the slope and the symmetric-power moment.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

namespace Radicals
open Selected

variable {E : Type*} [Field E] [NumberField E] {u : ℚ} (r : Radicals u E)
  {M : Pairing E} (h : M.det ≠ 0)

include h

theorem rowPrice_q (n : ℕ) (t a : ℝ) :
    ∑ i : Rows n, q n t a i.val * rowPrice r.z M n i =
    J n * a * height r.z (M 0) - n*t * (∑ j ∈ range (n+1), log (n.choose j)) / 2 := by
  simp_rw [r.rowPrice_eq h]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    q n t a i * ((2 * (i:ℝ) - n) * height r.z (M 0) - log (n.choose i)/2))]
  rw [← linear_moment n t a, ← binomial_reversal n t a,
      sum_mul,div_eq_mul_inv _ (2:ℝ),sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem rowPrice_affine (n : ℕ) (a b : ℝ) :
    ∑ i : Rows n, ((i.val:ℝ) * a + b) * rowPrice r.z M n i =
    J n * a * height r.z (M 0) - (n*a/2+b) * (∑ j ∈ range (n+1), log (n.choose j)) / 2 := by
  by_cases hn : n = 0
  · subst n
    simp [r.rowPrice_eq h,J,Rows]
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he := r.rowPrice_q h n ((n*a/2+b)/n) a
  rw [mul_div_cancel₀ _ hn'] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i _ => congrArg (· * rowPrice r.z M n i) ?_
  rw [q,mul_div_cancel₀ _ hn']
  ring

theorem rowPrice_centered (n : ℕ) (a b : ℝ) :
    (∑ i : Rows n, ((i.val:ℝ) * a + b) * rowPrice r.z M n i) -
      (n*a/2 + b) * (∑ i : Rows n, rowPrice r.z M n i) =
    J n * a * height r.z (M 0) := by
  have he := r.rowPrice_affine h n 0 1
  simp only [mul_zero,zero_add,one_mul,zero_mul,zero_div] at he
  rw [r.rowPrice_affine h,he]
  ring

end Radicals
end ErdosWoods.Comparison.Orders
