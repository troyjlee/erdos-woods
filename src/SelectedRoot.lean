import OrdersStability
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Principal local radicals without adjoining additional fields

Among the twelve roots of unity take one nearest to U at each finite
place. The other eleven distances dominate those from the chosen root.
Their product therefore recovers the absolute value of 12 and gives the
required contact even above 2 and 3.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith

namespace Radicals
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

theorem exists_nearest (v : FinPlace E) :
    ∃ w : E, w^12 = 1 ∧ ∀ η : E, η^12 = 1 → v.abv (r.U-w) ≤ v.abv (r.U-η) := by
  obtain ⟨i,_,hi⟩ := exists_min_image (range 12) (fun i => v.abv (r.U-r.z^i))
    (nonempty_range_iff.mpr (by decide))
  refine ⟨r.z^i, by rw [← pow_mul,mul_comm,pow_mul,r.prim.pow_eq_one,one_pow], ?_⟩
  intro η hη
  obtain ⟨j,hj,rfl⟩ := r.prim.eq_pow_of_pow_eq_one hη
  exact hi j (mem_range.mpr hj)

def nearest (v : FinPlace E) : E := (r.exists_nearest v).choose

theorem nearest_pow (v : FinPlace E) : (r.nearest v)^12 = 1 :=
  (r.exists_nearest v).choose_spec.1

theorem nearest_le (v : FinPlace E) {η : E} (hη : η^12 = 1) :
    v.abv (r.U-r.nearest v) ≤ v.abv (r.U-η) :=
  (r.exists_nearest v).choose_spec.2 η hη

theorem nearest_factor (v : FinPlace E) (i : ℕ) :
    v.abv (1-r.z^i) ≤ v.abv (r.U-r.z^i*r.nearest v) := by
  have hη : (r.z^i*r.nearest v)^12 = 1 := by
    rw [mul_pow,r.nearest_pow,mul_one,← pow_mul,mul_comm,pow_mul,r.prim.pow_eq_one,one_pow]
  have le := v.isNonarchimedean (-(r.U-r.nearest v)) (r.U-r.z^i*r.nearest v)
  rw [AbsoluteValue.map_neg, max_eq_right (r.nearest_le v hη),
    show -(r.U-r.nearest v) + (r.U-r.z^i*r.nearest v) = (1-r.z^i)*r.nearest v by ring,
    map_mul, unit_abv (r.nearest_pow v), mul_one] at le
  exact le

open Polynomial in
theorem factor_at {w : E} (hw : w^12 = 1) :
    (∏ i ∈ range 11, (r.U-r.z^(i+1)*w)) * (r.U-w) = (t:E)-1 := by
  have h := X_pow_sub_C_eq_prod r.prim (by decide) hw
  apply_fun Polynomial.eval r.U at h
  rw [eval_sub,eval_pow,eval_X,r.root,eval_C,eval_prod,
      show 12 = 11+1 from rfl,prod_range_succ'] at h
  simpa only [eval_sub,eval_X,eval_C,pow_zero,one_mul] using h.symm

theorem nearest_contact (v : FinPlace E) :
    v.abv (12:E) * v.abv (r.U-r.nearest v) ≤ v.abv ((t:E)-1) := by
  have eq : ∏ i ∈ range 11, (1-r.z^(i+1)) = (12:E) := by
    simpa only [Nat.cast_ofNat, show (11:E)+1 = (12:E) by norm_num] using
      (IsPrimitiveRoot.prod_one_sub_pow_eq_order (n:=11) r.prim)
  rw [← r.factor_at (r.nearest_pow v),map_mul,← eq,map_prod,map_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => v.abv.nonneg _)
    (fun i _ => r.nearest_factor v (i+1))) (v.abv.nonneg _)

theorem nearest_log (v : FinPlace E) (ht : |(t:ℝ)| < 1) :
    -log (v.abv ((t:E)-1)) + log (v.abv (12:E)) ≤ -log (v.abv (r.U-r.nearest v)) := by
  have a := v.abv.pos (show (12:E) ≠ 0 by norm_num)
  have b := v.abv.pos (r.distance_ne ht (r.nearest_pow v))
  have h := log_le_log (mul_pos a b) (r.nearest_contact v)
  rw [log_mul a.ne' b.ne'] at h
  linarith

end Radicals

#print axioms Radicals.nearest_log
end ErdosWoods.Comparison.Orders
