import SelectedCascadeProgrammed
import OAI.NumberTheory.Beal.Degree.Multinomial
/-! Rational approximation with no denominators at the transfer place. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Filter Topology
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

def localRing : Subring ℚ where
  carrier := {q | v.abv (algebraMap ℚ K q) ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v.abv (algebraMap ℚ K (x+y)) ≤ 1
    rw [map_add]
    exact (v.isNonarchimedean _ _).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change v.abv (algebraMap ℚ K (x*y)) ≤ 1
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hx).trans hy
  neg_mem' := by
    intro x hx
    change v.abv (algebraMap ℚ K (-x)) ≤ 1
    rwa [map_neg, v.abv.map_neg]

def put (F : Type) [Field F] [CharZero F] : localRing v →+* F :=
  (algebraMap ℚ F).comp (localRing v).subtype

theorem put_comp {E F : Type} [Field E] [CharZero E] [Field F] [CharZero F]
    (e : E →+* F) : e.comp (put v E) = put v F := by
  ext x
  simp [put]

private theorem dense_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∃ a : ℕ → localRing v, Tendsto (put v ℂ ∘ a) atTop (𝓝 (x:ℂ)) := by
  let d (n : ℕ) := 1+n*v.resPrime.val
  have hp : v.abv v.resPrime.val < 1 := by
    simpa using (v.abv_lt_one_iff _).mpr v.resPrime_mem
  have hn (n : ℕ) : v.abv (d n) = 1 :=
    Degree.av_eq_one_of_coprime v.isNonarchimedean hp
      ((Nat.coprime_add_mul_right_right ..).mpr (Nat.coprime_one_right _))
  let a (n : ℕ) : localRing v :=
    ⟨(⌊x * d n⌋₊ : ℚ) / d n, by
      change v.abv (algebraMap ℚ K ((⌊x * d n⌋₊ : ℚ) / d n)) ≤ 1
      rw [map_div₀, map_natCast, map_natCast, map_div₀, hn, div_one]
      exact v.isNonarchimedean.apply_natCast_le_one (map_zero_le _ 1) (map_one _)⟩
  have h₁ : Tendsto d atTop atTop := tendsto_atTop_mono (f := id)
    (fun i => (Nat.le_mul_of_pos_right i v.resPrime.property.pos).trans
      (Nat.le_add_left ..)) tendsto_id
  have h₂ : Tendsto (fun n => (d n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h₁
  refine ⟨a,?_⟩
  simpa [Function.comp_def, put, a] using
    (Complex.continuous_ofReal.tendsto x).comp ((tendsto_nat_floor_mul_div_atTop hx).comp h₂)

theorem local_dense : Jacobi.Approx.Dense (put v ℂ) := by
  intro x
  rcases le_total 0 x with h | h
  · exact dense_nonneg v h
  obtain ⟨a,ha⟩ := dense_nonneg v (neg_nonneg.mpr h)
  exact ⟨fun n => -a n, by simpa [Function.comp_def] using ha.neg⟩

#print axioms local_dense
end ErdosWoods.Comparison.Orders.Cascade
