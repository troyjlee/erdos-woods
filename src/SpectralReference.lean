import SpectralAxis

/-!
# Reference gauges for conjugate bands including contact
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix Filter OAI.NumberTheory.Beal
open scoped Topology Matrix ComplexConjugate
open Trace
namespace Axis
variable {D : Type} {u : D → Bool} {B : D → Band} {i j : D}

theorem compatible (h : Apart u B) :
    letI := order h
    Intervals.Compatible (signs h) B := by
  let := order h
  have hh (i j : D) (e : i < j) : right (u i) (B i) ≤ left (u j) (B j) :=
    (list h).apart e
  have inv {I J : Band} (h' : J.lo⁻¹ ≤ I.hi⁻¹) :
      I.lo < J.lo ∧ I.hi < J.hi := by
    have he : I.hi ≤ J.lo := le_of_not_gt fun h => by
      have hI := one_div_lt_one_div_of_lt J.pos h
      simp only [one_div] at hI
      exact hI.not_ge h'
    exact ⟨I.lt.trans_le he,he.trans_lt J.lt⟩
  constructor
  · intro i j e hi hj
    change u i = _ at hi
    change u j = _ at hj
    have h' := hh i j e
    rw [hi,hj] at h'
    exact inv (neg_le_neg_iff.mp h')
  · intro i j e hi hj
    change u i = _ at hi
    change u j = _ at hj
    have h' := hh i j e
    rw [hi,hj] at h'
    exact inv h'

def signal (u : D → Bool) (z : ℂ) (i : D) := if u i then conj z else z

variable [Fintype D]

def cross (u : D → Bool) (B : D → Band) (i j : D) :=
  Intervals.kernel (left (u i) (B i)) (right (u i) (B i))
    (left (u j) (B j)) (right (u j) (B j))

def pivots (u : D → Bool) (B : D → Band) := -(∑ i, ∑ j, cross u B i j) / 4

theorem actual (h : Apart u B) (J : @Intervals D (order h)) :
    letI := order h
    (J.gauge (signs h) (compatible h)).factor = (list h).original J := by
  let := order h
  refine sum_congr rfl fun i _ => ?_
  rw [J.log_lower,J.log_upper]
  change (B i).lo⁻¹ * log (J.factor (!u i) i i) +
      (B i).hi⁻¹ * -log (J.factor (u i) i i) =
    right (u i) (B i) * log (J.T i i) - left (u i) (B i) *
      log (J.reflect.T (OrderDual.toDual i) (OrderDual.toDual i))
  cases u i <;> simp [right,left,Intervals.factor] <;> ring

theorem reference (h : Apart u B) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Gauge B, pivots u B - ε ≤ g.factor ∧
      ∀ z : ℂ, g.value (signal u z) = (∑ i, (B i).width) * ‖z‖^2 := by
  let := order h
  obtain ⟨J,hm,hp⟩ := (list h).choose he
  refine ⟨J.gauge (signs h) (compatible h),?_,fun z => ?_⟩
  · rw [actual]
    exact hp
  · change (J.gauge (signs h) (compatible h)).value ((signs h).entry z) = _
    rw [J.value]
    congr 1
    exact sum_congr rfl fun i _ => (hm i).trans (width _ _)

#print axioms reference
end Axis
end ErdosWoods.Comparison.Orders.Cascade
