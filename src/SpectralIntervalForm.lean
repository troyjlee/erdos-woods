import SpectralResidueRows

/-!
# The upper triangular factor of the interval metric
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

theorem eigen (k i : D) :
    J.b i * J.W k i + J.mass i * (∑ l ∈ before i, J.W k l) = J.b k * J.W k i := by
  rw [J.row_prefix]
  rcases lt_trichotomy k i with h|rfl|h
  · simp only [W,of_apply,ite_eq_left h,ite_eq_right h.ne]
    have := sub_ne_zero.mpr (J.increasing h).ne'
    field_simp
    ring
  · simp
  · simp [J.upper h,h.not_gt]

def T : Matrix D D ℝ := Matrix.of fun i j => J.W i j / √(J.residue univ i)

def form : Matrix D D ℝ := J.Tᵀ * J.T

theorem T_upper (h : j < i) : J.T i j = 0 := by simp [T,J.upper h]

theorem T_positive (i : D) : 0 < J.T i i := by
  rw [T,of_apply,J.diagonal]
  exact div_pos (J.res_pos _ _) (sqrt_pos.mpr (J.res_pos _ _))

theorem form_symm (i j : D) : J.form i j = J.form j i := by
  simp only [form,mul_apply,transpose_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem form_entry (i j : D) :
    J.form i j = ∑ k, J.W k i * J.W k j / J.residue univ k := by
  simp only [form,mul_apply,transpose_apply,T,of_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [div_mul_div_comm,mul_self_sqrt (J.res_pos _ _).le]

theorem row_mass (i : D) : ∑ j, J.form i j = J.mass i := by
  simp_rw [J.form_entry]
  rw [sum_comm,←J.column i]
  refine sum_congr rfl fun k _ => ?_
  rw [←sum_div,←mul_sum,J.rows,mul_div_cancel_right₀ _ (J.res_pos _ _).ne']

def action (P : Matrix D D ℝ) (i j : D) :=
  J.b i * P i j + J.mass i * (∑ k ∈ before i, P k j)

theorem action_eq (i j : D) :
    J.action J.form i j = ∑ k, J.b k * J.W k i * J.W k j / J.residue univ k := by
  simp only [action,form_entry]
  rw [sum_comm (s:=before i),mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [←sum_div,←sum_mul,←J.eigen k i]
  ring

theorem adjoint (i j : D) : J.action J.form i j = J.action J.form j i := by
  rw [J.action_eq,J.action_eq]
  exact sum_congr rfl fun _ _ => by ring

#print axioms row_mass
#print axioms adjoint
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
