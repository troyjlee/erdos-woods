import OrdersFlags
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import Mathlib.Tactic.GCongr

/-!
# A local-to-global bound on the mass of a single flag

Use the algebraic number b (U − ω)^12. It is nonzero, has absolute value
at most 1 at finite places, and at most b · 2^12 at infinity. This also
handles the cases where the degree of the splitting field drops.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {E : Type*} [Field E] [NumberField E]

theorem finite_loss {x : E} (ne : x ≠ 0)
    (integral : ∀ v : FinPlace E, v.abv x ≤ 1)
    {C : ℝ} (arch : ∀ v : InfinitePlace E, log (v x) ≤ C)
    (s : Finset (FinPlace E)) :
    ∑ v ∈ s, v.place.weight * (-log (v.abv x)) ≤ C := by
  let f := fun v : Place E => v.weight * log (v.abv x)
  have hf : Function.HasFiniteSupport f := by
    refine (Place.hasFiniteMulSupport ne).subset ?_
    intro v hv (h : v.abv x = 1)
    exact hv (by simp [f,h])
  have hf' : Function.HasFiniteSupport (fun v : FinPlace E => f v.place) :=
    (show (Function.support f).Finite from hf).preimage Place.fin_injective.injOn
  let u := s ∪ hf'.toFinset
  have hs : Function.support (fun v : FinPlace E => f v.place) ⊆ (u:Set (FinPlace E)) := by
    intro v hv
    exact mem_union_right _ (hf'.mem_toFinset.mpr hv)
  have eq : ∑ᶠ v, f v = 0 := Place.product_formula x
  rw [Place.finsum_split hf, finsum_eq_sum_of_support_subset _ hs] at eq
  calc
    _ ≤ ∑ v ∈ u, v.place.weight * (-log (v.abv x)) := by
      refine sum_le_sum_of_subset_of_nonneg subset_union_left fun v _ _ => ?_
      exact mul_nonneg v.place.weight_pos.le (neg_nonneg.mpr
        (log_nonpos (v.abv.nonneg _) (integral v)))
    _ = ∑ v : InfinitePlace E, f (.inf v) := by
      rw [eq_neg_of_add_eq_zero_left eq, ← sum_neg_distrib]
      exact sum_congr rfl fun v _ => mul_neg _ _
    _ ≤ ∑ v : InfinitePlace E, (Place.inf v).weight * C := by
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (arch v) (Place.inf v).weight_pos.le
    _ = C := by rw [← sum_mul, Place.sum_weight_inf, one_mul]

omit [NumberField E] in
theorem unit_abv {w : E} (hw : w^12 = 1) (v : AbsoluteValue E ℝ) :
    v w = 1 := by
  apply (pow_left_inj₀ (v.nonneg w) zero_le_one (by decide : 12 ≠ 0)).mp
  rw [← map_pow,hw,map_one,one_pow]

namespace Radicals
variable {t : ℚ} (r : Radicals t E) {a : ℤ} {b : ℕ} {w : E}

theorem cleared_integral (rat : b * t = (a:ℚ)) (hw : w^12 = 1)
    (v : FinPlace E) : v.abv (b * (r.U-w)^12) ≤ 1 := by
  have hb : v.abv (b:E) ≤ 1 := by simpa using v.abv_le_one (b : 𝓞 E)
  have h0 : (b:E) * r.U ^12 = (a:E) := by
    rw [r.root]
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
      congrArg (fun q : ℚ => (q:E)) rat
  have hu : v.abv (b:E) * (v.abv r.U)^12 ≤ 1 := by
    rw [← map_pow, ← map_mul,h0]
    simpa using v.abv_le_one (a : 𝓞 E)
  have h := v.isNonarchimedean r.U (-w)
  rw [← sub_eq_add_neg,AbsoluteValue.map_neg,unit_abv hw] at h
  rw [map_mul,map_pow]
  rcases le_max_iff.mp h with h|h
  · exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (v.abv.nonneg _) h 12) (v.abv.nonneg _)) hu
  · exact (mul_le_of_le_one_right (v.abv.nonneg _) (pow_le_one₀ (v.abv.nonneg _) h)).trans hb

theorem arch_distance (ht : |(t:ℝ)| < 1) (hw : w ^ 12 = 1)
    (u : InfinitePlace E) : u (r.U - w) ≤ 2 := by
  let v := (Place.inf u).abv
  have hu : v r.U ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (v.nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
    rw [← map_pow,r.root,one_pow]
    change u (t:E) ≤ _
    rw [u.map_ratCast]
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    exact ht.le
  have h := v.add_le r.U (-w)
  rw [← sub_eq_add_neg,AbsoluteValue.map_neg,unit_abv hw] at h
  exact h.trans (by linarith only [hu])

theorem distance_ne (ht : |(t:ℝ)| < 1) (hw : w^12 = 1) : r.U - w ≠ 0 := by
  intro h
  have he : t = 1 := by
    apply Rat.cast_injective (α:=E)
    rw [← r.root,sub_eq_zero.mp h,hw,Rat.cast_one]
  simp [he] at ht

/-- A place on which the flag is w earns at most one sixth of the
logarithmic proximity of U to w. -/
theorem flag_bound (ht : |(t:ℝ)| < 1) (hb : 0 < b)
    (rat : b * t = (a:ℚ)) (hw : w^12 = 1)
    (s : Finset (FinPlace E)) (weight : FinPlace E → ℝ)
    (close : ∀ v ∈ s, 6 * weight v ≤ -log (v.abv (r.U-w))) :
    (∑ v ∈ s, v.place.weight * weight v) ≤ (log b/12 + log 2) / 6 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have be : (b:E) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hu := r.distance_ne ht hw
  have h := r.cleared_integral rat hw
  have hi : ∀ u : InfinitePlace E, log (u (b * (r.U-w)^12)) ≤ log b + 12 * log 2 := by
    intro u
    have hp : 0 < u (r.U-w) := (Place.inf u).abv.pos hu
    have he := Real.log_le_log hp (r.arch_distance ht hw u)
    rw [map_mul,map_pow,u.map_natCast,Real.log_mul hb'.ne' (pow_pos hp _).ne',Real.log_pow]
    norm_num
    linarith only [he]
  have hf := finite_loss (mul_ne_zero be (pow_ne_zero 12 hu)) h hi s
  have hg : 72 * (∑ v ∈ s, v.place.weight * weight v) ≤ log b + 12*log 2 := by
    apply le_trans _ hf
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have vl : v.abv (b:E) ≤ 1 := by simpa using v.abv_le_one (b : 𝓞 E)
    have hl := log_nonpos (v.abv.nonneg _) vl
    rw [mul_left_comm, map_mul, map_pow, log_mul (v.abv.pos be).ne'
      (pow_pos (v.abv.pos hu) _).ne',log_pow]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    norm_num
    linarith only [hl,close v hv]
  linarith only [hg]
end Radicals

#print axioms Radicals.flag_bound
end ErdosWoods.Comparison.Orders
