import SelectedCascadeTrails
/-! At a common attenuated radius, the outer roots exactly complement the interior. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

open Gate
variable {a : Hop D N → ℂ} {b : D → ℂ} {r : ℝ}
  (ha : ∀ i, ‖a i‖ = r)

include ha in
theorem step_size (x : Point D N → ℂ) :
    size (move a *ᵥ x) = r^2 * ∑ e : Hop D N, ‖x (dst e)‖^2 := by
  rw [size_eq,split_out]
  simp [move_apply,ha,mul_pow,mul_sum]

include ha in
theorem rev_size (x : Point D N → ℂ) :
    size ((move a)ᵀ *ᵥ x) = r^2 * ∑ e : Hop D N, ‖x (src e)‖^2 := by
  rw [size_eq,split_in]
  simp [back_apply,ha,mul_pow,mul_sum]

include ha in
theorem damp (hr : 0 ≤ r) (h : r < 1) : Damping (move a) r := by
  refine ⟨hr,h,fun x => ?_,fun x => ?_⟩
  · rw [step_size ha,size_eq,split_in]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  rw [rev_size ha,size_eq,split_out]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

include ha in
theorem socket (hb : ∀ d, ‖b d‖ = r) (hr : 0 ≤ r) (h : r < 1) :
    Socket (move a) (heads b) r := by
  have h' : r^2 ≤ 1 := by nlinarith
  constructor
  · intro x
    rw [step_size ha,size_eq,size_eq x,split_in,add_comm]
    simp only [heads_apply,norm_mul,hb,mul_pow,← mul_sum,←mul_add]
    exact mul_le_of_le_one_left (by positivity) h'
  intro x y
  rw [size_eq,split_in,size_eq x,split_out,size_eq y]
  simp only [Pi.add_apply,Pi.neg_apply,root_apply,first_apply,skip_apply,back_apply,
    neg_zero,zero_add,add_zero,norm_neg,norm_mul,ha,hb,mul_pow,←mul_sum]
  rw [add_comm]
  exact add_le_add ((mul_le_of_le_one_left (by positivity) h').trans
    (le_add_of_nonneg_right (by positivity))) le_rfl

#print axioms socket
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
