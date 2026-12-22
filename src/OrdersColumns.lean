import OrdersField
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Push

/-!
# Restricting the Galois group to the real coefficient field

The column of an automorphism is computed by its sign on z + 1/z.
A lift of one sign differs from the other by right multiplication by
a fixed automorphism. Both lifts within a sign are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open Polynomial NumberField Finset
open scoped Classical ComplexConjugate

/-- The two exponents used in the auxiliary rows. -/
def power (b : Bool) : ℕ := if b then 5 else 1

private theorem three_nonsquare (q : ℚ) : q^2 ≠ 3 := by
  intro h
  have h3 : IsSquare ((3 : ℕ) : ℚ) := ⟨q, by simpa only [sq, Nat.cast_ofNat] using h.symm⟩
  exact (by decide : Nat.Prime 3).prime.not_isSquare
    (Rat.isSquare_natCast_iff.mp h3)

namespace Radicals
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

abbrev coeff := IntermediateField.adjoin ℚ ({r.trace} : Set E)

theorem rank : Module.finrank ℚ r.coeff = 2 := by
  have irr : Irreducible (X ^ 2 - C (3:ℚ)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two three_nonsquare
  have hr : aeval r.trace (X ^ 2 - C (3:ℚ)) = 0 := by
    simp [r.trace_sq]
  rw [coeff, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r.trace),
    ← minpoly.eq_of_irreducible_of_monic irr hr (monic_X_pow_sub_C _ (by decide)),
    natDegree_X_pow_sub_C]

theorem trace_nrat : r.trace ∉ (⊥ : IntermediateField ℚ E) := by
  intro h
  obtain ⟨q, he⟩ := IntermediateField.mem_bot.mp h
  apply three_nonsquare q
  apply (algebraMap ℚ E).injective
  rw [map_pow, he, r.trace_sq, map_ofNat]

theorem trace_ne : r.trace ≠ -r.trace := by
  have hn : r.trace ≠ 0 := by
    intro h
    have hh := r.trace_sq
    rw [h] at hh
    norm_num at hh
  intro e
  apply hn
  exact (mul_eq_zero.mp (show (2:E)*r.trace = 0 by linear_combination e)).resolve_left (by norm_num)

theorem trace_sign (g : Gal(E/ℚ)) : g r.trace = r.trace ∨ g r.trace = -r.trace := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, r.trace_sq, map_ofNat]

def col (g : Gal(E/ℚ)) : Bool := decide (g r.trace ≠ r.trace)

theorem col_false (g : Gal(E/ℚ)) : r.col g = false ↔ g r.trace = r.trace := by
  simp [col]

theorem col_true (g : Gal(E/ℚ)) : r.col g = true ↔ g r.trace = -r.trace := by
  rcases r.trace_sign g with h | h
  · simp [col,h,r.trace_ne]
  · simp [col,h,Ne.symm r.trace_ne]

theorem action (g : Gal(E/ℚ)) :
    g r.z = r.z ^ power (r.col g) ∨ g r.z = (r.z ^ power (r.col g))⁻¹ := by
  have he : g r.trace = r.z ^ power (r.col g) + (r.z ^ power (r.col g))⁻¹ := by
    cases h : r.col g
    · rw [(r.col_false g).mp h]
      simp [trace,power]
    · rw [(r.col_true g).mp h]
      exact r.five_trace.symm
  rw [trace, map_add, map_inv₀] at he
  have h1 : g r.z ≠ 0 := map_ne_zero_iff g g.injective |>.mpr (r.prim.ne_zero (by decide))
  have h2 := pow_ne_zero (power (r.col g)) (r.prim.ne_zero (by decide))
  field_simp at he
  rw [← sub_eq_zero, ← sub_eq_zero (a := g r.z) (b := _⁻¹), ← mul_eq_zero]
  field_simp
  linear_combination he

theorem preserved (g c : Gal(E/ℚ)) (σ : E →+* ℂ)
    (hc : ∀ x, σ (c x) = conj (σ x)) : r.col (c * g) = r.col g := by
  have ht : (σ (g r.trace)) ^ 2 = (↑(Real.sqrt 3) : ℂ)^2 := by
    rw [← map_pow, ← map_pow, r.trace_sq, map_ofNat, map_ofNat, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Complex.ofReal_ofNat]
  have he : (c*g) r.trace = g r.trace := by
    apply σ.injective
    rw [AlgEquiv.mul_apply, hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h <;> simp [h]
  simp only [col, he]

variable [IsGalois ℚ E]

theorem other : ∃ g : Gal(E/ℚ), g r.trace = -r.trace := by
  have hn := mt (IsGalois.mem_bot_iff_fixed (F := ℚ) r.trace).mpr r.trace_nrat
  obtain ⟨g, hg⟩ := not_forall.mp hn
  exact ⟨g, (r.trace_sign g).resolve_left hg⟩

/-- The lifting degree is the number of automorphisms fixing the trace. -/
def lifts : Lifts Gal(E/ℚ) where
  col := r.col
  degree := #{g : Gal(E/ℚ) | r.col g = false}
  pos := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,(r.col_false 1).mpr rfl⟩⟩
  count σ := by
    cases σ
    · rfl
    obtain ⟨h, hh⟩ := r.other
    refine card_equiv (Equiv.mulRight h) fun g => ?_
    simp only [mem_filter, mem_univ, true_and, r.col_true, r.col_false]
    change _ ↔ g (h r.trace) = r.trace
    rw [hh,map_neg,neg_eq_iff_eq_neg]

end Radicals

#print axioms Radicals.rank
#print axioms Radicals.action
#print axioms Radicals.preserved
#print axioms Radicals.lifts
end ErdosWoods.Comparison.Orders
