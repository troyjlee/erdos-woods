import OrdersColumns

/-!
# The split coordinate frame and coefficient-field flags

In split coordinates (a,b) the actual row is (a+b,az+b/z).
Vanishing of a determinant tests equality of the associated lines.
The slope proof treats the vertical line separately.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField IntermediateField

variable {E : Type*} [Field E]

def row (z a b : E) : Fin 2 → E := ![a+b,a*z+b*z⁻¹]
def flag (z w : E) := row z w 1

def aligned (u v : Fin 2 → E) : Prop := u 0 * v 1 = u 1 * v 0

theorem split_det (z a b c d : E) :
    row z a b 0 * row z c d 1 - row z a b 1 * row z c d 0 =
      (a*d - b*c)*(z⁻¹-z) := by
  simp [row]
  ring

theorem aligned_swap (z a b : E) : row z⁻¹ a b = row z b a := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [row,add_comm]

theorem same_trace (z : E) (hz : z ≠ 0) (v : E) (hv : v ≠ 0)
    (h : z + z⁻¹ = v + v⁻¹) : z = v ∨ z = v⁻¹ := by
  field_simp at h
  rw [← sub_eq_zero, ← sub_eq_zero (a := z) (b := v⁻¹), ← mul_eq_zero]
  field_simp
  linear_combination h

namespace Radicals
variable {t : ℚ} [NumberField E] (r : Radicals t E)

theorem determinant_unit : (r.z⁻¹-r.z)^2 = -1 := by
  have hn := r.prim.ne_zero (by decide)
  have hm := r.trace_sq
  unfold trace at hm
  field_simp at hm ⊢
  linear_combination hm

theorem signed_det : r.z⁻¹-r.z ≠ 0 := by
  intro h
  have he := r.determinant_unit
  rw [h] at he
  norm_num at he

theorem distinct (w v : E) :
    aligned (flag r.z w) (flag r.z v) ↔ w = v := by
  unfold aligned flag
  rw [← sub_eq_zero,split_det,mul_one,one_mul]
  exact (mul_eq_zero_iff_right r.signed_det).trans sub_eq_zero

theorem nonzero (a b : E) (h : a ≠ 0 ∨ b ≠ 0) : row r.z a b ≠ 0 := by
  intro e
  rcases h with h | h
  · have he := split_det r.z a b 0 1
    simp only [e, Pi.zero_apply,zero_mul,sub_zero,mul_one,mul_zero] at he
    exact mul_ne_zero h r.signed_det he.symm
  · have he := split_det r.z a b 1 0
    simp only [e, Pi.zero_apply,zero_mul,sub_zero,mul_one,mul_zero,zero_sub] at he
    exact mul_ne_zero (neg_ne_zero.mpr h) r.signed_det he.symm

/-- The action on the roots of unity does not require a choice of lift of
the column embedding. -/
theorem flag_action (g : Gal(E/ℚ)) (w : E) (hw : w ^ 12 = 1) :
    aligned (fun i => g (flag r.z w i))
      (flag (r.z ^ power (r.col g)) (w ^ power (r.col g))) := by
  obtain ⟨j,_,rfl⟩ := r.prim.eq_pow_of_pow_eq_one hw
  unfold aligned
  simp only [flag,row,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    map_mul, map_add, map_pow, map_one, map_inv₀, one_mul]
  have hz := r.prim.ne_zero (by decide)
  rw [show (r.z ^ j) ^ power (r.col g) = (r.z ^ power (r.col g)) ^ j by
    rw [← pow_mul, ← pow_mul, mul_comm]]
  rcases r.action g with h|h
  · rw [h,mul_comm]
  · rw [h,inv_pow,inv_inv]
    field_simp
    ring

variable [IsGalois ℚ E]

theorem flag_slope (w : E) (hw : w ^ 12 = 1) (hne : flag r.z w 0 ≠ 0) :
    flag r.z w 1 / flag r.z w 0 ∈ r.coeff := by
  rw [← IsGalois.fixedField_fixingSubgroup r.coeff, mem_fixedField_iff]
  intro g hg
  have he := (mem_fixingSubgroup_iff r.coeff g).mp hg r.trace
    (mem_adjoin_simple_self ℚ r.trace)
  have hs := r.flag_action g w hw
  rw [(r.col_false g).mpr he, show power false = 1 from rfl, pow_one, pow_one] at hs
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff g g.injective).mpr hne) hne, mul_comm _ (g _)]
  exact hs.symm

theorem flag_descent (w : E) (hw : w ^ 12 = 1) :
    ∃ b : Fin 2 → r.coeff, b ≠ 0 ∧
      aligned (flag r.z w) (fun i => (b i:E)) := by
  by_cases h : flag r.z w 0 = 0
  · refine ⟨![0,1], fun he => ?_, ?_⟩
    · simpa using congrFun he 1
    · simp [aligned,h]
  · refine ⟨![1,⟨_,r.flag_slope w hw h⟩], fun he => ?_, ?_⟩
    · simpa using congrFun he 0
    · simpa only [aligned,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        IntermediateField.coe_one, mul_one] using mul_div_cancel₀ (flag r.z w 1) h
end Radicals

#print axioms Radicals.flag_descent
#print axioms Radicals.determinant_unit
end ErdosWoods.Comparison.Orders
