import SelectedPoles

/-!
# Nonnegative common factors of the marked rows

The orientation is integral at every finite place. The local common
factor has finite support. Any finite partial sum is therefore bounded
by the full correction, with no restriction on which primes are used.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Selected
variable {E : Type*} [Field E] [NumberField E]

theorem evaluate_integral (v : FinPlace E) (x : Slot) (f : ℕ → ℕ)
    {t : E} (ht : v.abv t ≤ 1) : v.abv (x.evaluate f t) ≤ 1 := by
  have hn : (range (x.i+1)).Nonempty := nonempty_range_iff.mpr (by omega)
  unfold Slot.evaluate
  refine (v.isNonarchimedean.apply_sum_le_sup hn).trans ((sup'_le_iff _ _).mpr ?_)
  intro i _
  rw [map_mul,map_pow]
  have hc : v.abv (x.coeff i:E) ≤ 1 := by simpa using v.abv_le_one (x.coeff i : 𝓞 E)
  exact (mul_le_of_le_one_right (v.abv.nonneg _) (pow_le_one₀ (v.abv.nonneg _) ht)).trans hc

theorem pole_support (q : Ratio) (x : Slot) :
    Function.HasFiniteSupport (fun v : FinPlace E => pole q v x) := by
  have h := (Place.hasFiniteSupport_log (q.b:E)).comp_of_injective
    (g:=Place.fin) Place.fin_injective
  exact h.neg.mul_right (fun _ => ((x.i:ℝ)+x.k/12))

theorem sum_subset_finsum {α : Type*} {f : α → ℝ} (hf : Function.HasFiniteSupport f)
    (pos : ∀ x, 0 ≤ f x) (A : Finset α) : ∑ x ∈ A, f x ≤ ∑ᶠ x, f x := by
  classical
  have le : Function.support f ⊆ (A ∪ hf.toFinset : Finset α) :=
    fun _ hv => mem_union_right _ (hf.mem_toFinset.mpr hv)
  rw [finsum_eq_sum_of_support_subset _ le]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => pos x

end Selected
namespace Radicals
open Selected
variable {q : Ratio} {E : Type*} [Field E] [NumberField E] (r : Radicals q.value E)

theorem oriented_abv (v : FinPlace E) {s : Size} {x : Slot} (hx : x ∈ s.slots) :
    v.place.abvMax (r.oriented v x) =
      max (v.abv (r.localRoot v ^ x.k * x.direct (r.localRoot v ^ 12)))
        (v.abv (x.reversed (r.localRoot v ^ 12))) := by
  unfold oriented localRoot
  split
  · rw [r.finite_row v hx,max_comm]
  rw [mark,r.root,r.finite_row v hx]

theorem oriented_integral (v : FinPlace E) {s : Size} {x : Slot} (hx : x ∈ s.slots)
    (hq : q.Primitive) : v.place.abvMax (r.oriented v x) ≤ 1 := by
  have h := r.localRoot_integral v hq
  have h₁ : v.abv (r.localRoot v ^ 12) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ (v.abv.nonneg _) h
  rw [r.oriented_abv v hx,map_mul,map_pow]
  apply max_le
  · exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
      (evaluate_integral v x _ h₁)).trans (pow_le_one₀ (v.abv.nonneg _) h)
  exact evaluate_integral v x _ h₁

theorem common_nonneg (v : FinPlace E) {s : Size} {x : Slot} (hx : x ∈ s.slots)
    (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) : 0 ≤ r.common v x := by
  rw [r.common_oriented v hx hq small]
  exact neg_nonneg.mpr (log_nonpos (v.place.abvMax_nonneg _) (r.oriented_integral v hx hq))

theorem common_support (x : Slot) :
    Function.HasFiniteSupport (fun v : FinPlace E => r.common v x) :=
  (pole_support q x).sub (finiteSupport (r.mark x))

theorem common_finite (x : Slot) :
    Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * r.common v x) :=
  (r.common_support x).mul_right (fun v => v.place.weight)

theorem common_sum_bound (A : Finset (FinPlace E)) {s : Size} {x : Slot} (hx : x ∈ s.slots)
    (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) :
    ∑ v ∈ A, v.place.weight * r.common v x ≤
      ∑ᶠ v : FinPlace E, v.place.weight * r.common v x :=
  sum_subset_finsum (r.common_finite x)
    (fun v => mul_nonneg v.place.weight_pos.le (r.common_nonneg v hx hq small)) A

end Radicals
#print axioms Radicals.common_sum_bound
end ErdosWoods.Comparison.Orders
