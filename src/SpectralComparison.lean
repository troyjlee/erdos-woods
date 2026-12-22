import SelectedPrice
import SelectedStability
import Grid.Comparison.SixCollect

/-!
# The two-column height comparison for the six rational arguments

Equation (4) of Four consecutive integers, with the flags and evaluated
lines of sections 10 and 11. The readings here use the integral rows, so
the common factors are subtracted to recover the projective volume.
All terms carry the normalization of the number field places.

This file proves the implication from the comparison and local lower
bounds to the unrounded row estimate. No comparison is postulated.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral Selected
open scoped Classical

namespace Radicals
variable {q : Ratio} {E : Type*} [Field E] [NumberField E] (r : Radicals q.value E)

/-- The relative volume times log p at v, before the flag charge. -/
def volumeLog (s : Size) (L : FinPlace E → Reading) (v : FinPlace E) : ℝ :=
  s.layers (L v).one (L v).two * log v.resPrime.val - r.movement s v

/-- Each of the two embeddings pays for the same flag. -/
def flagLog (A : Finset ℕ) (v : FinPlace E) : ℝ :=
  2 * (r.selectedFlags A).weight v *
    height r.z (flag r.z ((r.selectedFlags A).root v))

/-- The normalized absolute spectral height inequality for these rows,
after the relative scalar contact charge has moved to the right. -/
def EquationFour (s : Size) (A : Finset ℕ) (L : FinPlace E → Reading) : Prop :=
  ∑ v ∈ points E A, v.place.weight * (r.volumeLog s L v - r.flagLog A v) ≤
    (∑ b, r.markHeight s b) + Infinity.total s + Finite.total s

variable {s : Size} {A : Finset ℕ} {L : FinPlace E → Reading}

theorem log_balance (s : Size) (A : Finset ℕ) (L : FinPlace E → Reading)
    {v : FinPlace E} (hv : v ∈ points E A) :
    (L v).net s v.resPrime.val (q.z.factorization v.resPrime.val) =
      (r.volumeLog s L v - r.flagLog A v) + r.movement s v := by
  unfold volumeLog flagLog
  rw [r.selected_fee A v hv]
  unfold Reading.net rate
  ring

/-- Reintroducing common factors exactly cancels their contribution to height. -/
theorem net_comparison (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (H : r.EquationFour s A L) :
    ∑ v ∈ points E A, v.place.weight *
      (L v).net s v.resPrime.val (q.z.factorization v.resPrime.val) ≤
      (denominator s:ℝ)*log q.b + arch s + phi s := by
  calc
    _ = (∑ v ∈ points E A, v.place.weight * (r.volumeLog s L v - r.flagLog A v)) +
        (∑ v ∈ points E A, v.place.weight * r.movement s v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => by rw [r.log_balance s A L hv,mul_add]
    _ ≤ _ := by
      unfold EquationFour at H
      unfold phi
      linarith only [H,r.selected_cost (points E A) hq small]

variable {y : ℕ} {j : Row}

theorem row_estimate (r : Radicals (Row.ratio y j).value E)
    (hy : Row.Ready y s.cut) (sub : relevant s y ⊆ A) (pr : ∀ p ∈ A, Nat.Prime p)
    (H : r.EquationFour s A L)
    (localBound : ∀ v ∈ points E A, (L v).Valid s v.resPrime.val j
      ((Row.ratio y j).exponents v.resPrime.val)) :
    RowEstimate s y j := by
  have eq : ∑ p ∈ relevant s y, needed s y j p = ∑ p ∈ A, needed s y j p := by
    rw [needed_sum hy.positive j sub pr,
      needed_sum hy.positive j (Subset.refl _) (fun _ h => relevant_prime h)]
  unfold RowEstimate
  rw [eq,← weight_sum E pr]
  apply le_trans _ (r.net_comparison (Row.primitive hy.positive j) (Row.small hy j) H)
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left ((localBound v hv).bound v.resPrime.property) v.place.weight_pos.le

#print axioms row_estimate
end Radicals
end ErdosWoods.Comparison.Orders
