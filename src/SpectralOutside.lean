import Grid.Comparison.SixAdjacentIdentity
import SpectralBenchmark

/-!
# The common factors are supported on the selected primes
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
open Selected
variable {s : Size} {y : ℕ} {j : Row}
  {E : Type} [Field E] [NumberField E] (r : Radicals (Row.ratio y j).value E)
  (v : FinPlace E) {x : Slot}

theorem units_outside (hy : 0 < y) {p : ℕ} (hp : p.Prime) (hn : p ∉ support y) (j : Row) :
    ¬ p ∣ (Row.ratio y j).a ∧ ¬ p ∣ (Row.ratio y j).b ∧ ¬ p ∣ (Row.ratio y j).z := by
  have hz (k : Row) : ¬ p ∣ (Row.ratio y k).z :=
    fun hd => hn (z_subset hy k (Nat.mem_primeFactors.mpr
      ⟨hp, hd, (Row.primitive hy k).2.2.1.ne'⟩))
  have ha : (Row.ratio y j).a ≤ 3 := by
    cases j <;> simp [Row.ratio,Nat.div_le_self]
  have hl := large_outside hy hp hn
  refine ⟨fun hd => ?_,?_,hz j⟩
  · have := Nat.le_of_dvd (Row.primitive hy j).1 hd
    omega
  cases j
  · exact hz .right
  · exact hz .left
  · exact hz .firstNeg
  · exact hz .first
  · exact hz .secondNeg
  · exact hz .second

theorem root_units (hy : 0 < y) (hn : v.resPrime.val ∉ support y) :
    v.abv (r.localRoot v) = 1 ∧ v.abv (1-r.localRoot v^12) = 1 := by
  let q := Row.ratio y j
  obtain ⟨ha,hb,hz⟩ := units_outside hy v.resPrime.property hn j
  have hq := Row.primitive hy j
  have a := ratio_norm v hq
  have eq : (q.b:E)*((q.value:E)-1) = -(q.z:E) := by
    simpa using congrArg (fun x : ℚ => (x:E)) (difference hq)
  have b := congrArg v.abv eq
  rw [nat_unit v ha,nat_unit v hb,one_mul] at a
  rw [map_mul,nat_unit v hb,one_mul,AbsoluteValue.map_neg,nat_unit v hz] at b
  rw [localRoot,ite_eq_right hb, r.root, v.abv.map_sub]
  refine ⟨?_,b⟩
  have h := r.localRoot_integral v hq
  rw [localRoot,ite_eq_right hb] at h
  refine le_antisymm h (le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0)
    (v.abv.nonneg _) ?_)
  rw [one_pow,← map_pow,r.root,a]

theorem adjacent_unit {u : E} (hu : v.abv u = 1) (hd : v.abv (1-u^12) = 1)
    (hx : x ∈ s.slots) (hl : limit s < v.resPrime.val) :
    1 ≤ max (v.abv (u^x.k * x.direct (u^12))) (v.abv (x.reversed (u^12))) := by
  rw [map_mul,map_pow,hu,one_pow,one_mul]
  by_cases hi : x.i = 0
  · have a := Slot.adjacent hx
    rw [Slot.Adjacent,ite_eq_left hi] at a
    apply le_max_of_le_left
    simp [Slot.direct,Slot.evaluate,hi,a]
  have ht : v.abv (u^12) ≤ 1 := by rw [map_pow,hu,one_pow]
  have h := v.isNonarchimedean (x.direct (u^12) * x.previous.reversed (u^12))
    (-(x.previous.direct (u^12) * x.reversed (u^12)))
  rw [← sub_eq_add_neg,Slot.adjacent_identity hx hi,map_mul,
    nat_unit v (Slot.lead_small hx hi v.resPrime.property hl),
    map_pow,hd,one_pow,one_mul,AbsoluteValue.map_neg,map_mul,map_mul] at h
  exact h.trans (max_le_max
    (mul_le_of_le_one_right (v.abv.nonneg _) (evaluate_integral v x.previous _ ht))
    (mul_le_of_le_one_left (v.abv.nonneg _) (evaluate_integral v x.previous _ ht)))

theorem common_zero (hy : Row.Ready y s.cut) (hn : v.resPrime.val ∉ Prices.primes s y)
    (hx : x ∈ s.slots) : r.common v x = 0 := by
  have hq := Row.primitive hy.positive j
  have hp : v.resPrime.val ∉ support y :=
    fun h => hn (Prices.subset s y (support_sub s y h))
  have hl : limit s < v.resPrime.val := lt_of_not_ge fun h =>
    hn (mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le h),v.resPrime.property⟩))
  obtain ⟨hu,hd⟩ := r.root_units v hy.positive hp
  have h := adjacent_unit v hu hd hx hl
  rw [← r.oriented_abv v hx] at h
  rw [r.common_oriented v hx hq (Row.small hy j),finiteLog,
    le_antisymm (r.oriented_integral v hx hq) h,log_one,neg_zero]

theorem movement_zero (hy : Row.Ready y s.cut) (hn : v.resPrime.val ∉ Prices.primes s y) :
    r.movement s v = 0 := by
  rw [r.movement_eq]
  refine sum_eq_zero fun b _ => sum_eq_zero fun x hx => ?_
  rw [r.common_zero v hy hn (mem_slots.mp hx).1,mul_zero]

#print axioms movement_zero
end ErdosWoods.Comparison.Orders.Radicals
