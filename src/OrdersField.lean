import Orders
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Splitting field and the two real columns

We work with the splitting field of X^12 − t itself. The argument only
requires t ≠ 0 and applies unchanged when t already has a nontrivial root.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Polynomial

structure Radicals (t : ℚ) (E : Type*) [Field E] [CharZero E] where
  U : E
  z : E
  root : U ^ 12 = (t : E)
  prim : IsPrimitiveRoot z 12

abbrev Extension (t : ℚ) := (X ^ 12 - C t).SplittingField

instance (t : ℚ) : NumberField (Extension t) :=
  NumberField.of_module_finite ℚ _

theorem galois {t : ℚ} (ht : t ≠ 0) : IsGalois ℚ (Extension t) :=
  IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C (n := 12) t (by norm_num) ht)

theorem radicals_exist {t : ℚ} (ht : t ≠ 0) : Nonempty (Radicals t (Extension t)) := by
  let E := Extension t
  have split := SplittingField.splits (X ^ 12 - C t)
  have hu := splits_X_pow_sub_one_of_X_pow_sub_C (algebraMap ℚ E) 12 ht split
  have h : (X ^ 12 - C (t : E)).Splits := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eq_ratCast] using split
  obtain ⟨u, e⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide)]; decide)
  have s : (X ^ 12 - 1 : E[X]).Splits := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] using hu
  have ng : (X ^ 12 - 1 : E[X]) ≠ 0 := by
    intro he
    have := congrArg (eval (0:E)) he
    simp at this
  have split' := s.of_dvd ng (cyclotomic.dvd_X_pow_sub_one 12 E)
  obtain ⟨z, hz⟩ := split'.exists_eval_eq_zero (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, natDegree_cyclotomic, Nat.totient_pos]
    decide)
  exact ⟨u, z, sub_eq_zero.mp (by simpa only [eval_sub, eval_pow, eval_X, eval_C] using e),
    isRoot_cyclotomic_iff.mp hz⟩

namespace Radicals
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

theorem complex (r : Radicals t E) : IsTotallyComplex E := by
  let F := IntermediateField.adjoin ℚ ({r.z} : Set E)
  let : IsCyclotomicExtension {12} ℚ F :=
    r.prim.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsTotallyComplex F := IsCyclotomicExtension.Rat.isTotallyComplex F
    (by decide : 2 < 12)
  exact NumberField.isTotallyComplex_of_algebra F E

def trace : E := r.z + r.z⁻¹

theorem neg : r.z ^ 6 = -1 := by
  have h : (r.z ^ 6) ^ 2 = (1:E) ^ 2 := by rw [← pow_mul, one_pow]; exact r.prim.pow_eq_one
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left
    (r.prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem cyclo : r.z ^ 4 - r.z ^ 2 + 1 = 0 := by
  have hh : r.z ^ 2 + 1 ≠ 0 := by
    intro h
    apply r.prim.pow_ne_one_of_pos_of_lt (l := 4) (by decide) (by decide)
    linear_combination (r.z ^ 2 - 1) * h
  apply mul_left_cancel₀ hh
  linear_combination r.neg

theorem trace_sq : r.trace ^ 2 = 3 := by
  have hz := r.prim.ne_zero (by decide)
  unfold trace
  field_simp
  linear_combination r.cyclo

theorem five_trace : r.z ^ 5 + (r.z ^ 5)⁻¹ = -r.trace := by
  have hz := r.prim.ne_zero (by decide)
  have h : r.z ^ 5 = -r.z⁻¹ := by field_simp; linear_combination r.neg
  rw [h, inv_neg, inv_inv, trace]
  ring
end Radicals

#print axioms radicals_exist
#print axioms Radicals.complex
#print axioms Radicals.trace_sq
end ErdosWoods.Comparison.Orders
