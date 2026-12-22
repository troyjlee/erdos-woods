import SpectralSinkForm

/-!
# Uniform archimedean cost of a full scalar sink

The upper bound uses the original size of the requested orders
and a single exterior envelope. It has no factor counting the steps
of the sink.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] [Fintype X] [Fintype ι] {K d : ℕ}

namespace Cost
variable (c : X → X → ℝ)

def exterior (core : Set X) (W : X → ℕ) :=
  ∑ x, ∑ y, if x ∈ core ∧ y ∉ core then |c x y + c y x| * (W y : ℝ) else 0

variable (T : Trail X ι K d) {U : ℕ} {W : X → ℕ}
  (order : ∀ x ∈ T.core, ∀ i, T.high x i ≤ U)
  (edge : ∀ x ∈ T.core, ∀ y ∈ T.core, c x y + c y x ≠ 0 → T.Aligned x y)
  (env : ∀ y ∉ T.core, ∀ j, j ≤ 2*K → ∀ i, T.ext j y i ≤ W y)

include order edge env in
omit [Fintype X] [Fintype ι] in
theorem entry (x y : X) (i : ι) :
    (c x y + c y x) * (amount T x y i : ℝ) ≤
    U * (if x ∈ T.core ∧ y ∉ T.core then |c x y + c y x| * (W y : ℝ) else 0) := by
  by_cases hx : x ∈ T.core
  · by_cases hy : y ∈ T.core
    · by_cases h : c x y + c y x = 0
      · simp [h,hy]
      · have he : amount T x y i = 0 :=
          sum_eq_zero fun j _ => T.aligns j i hx hy (edge x hx y hy h)
        simp [he,hy]
    · rw [ite_eq_left ⟨hx,hy⟩]
      have he : amount T x y i ≤ U * W y :=
        T.miss_bound i order hy fun j hj => env y hy j hj i
      calc
        _ ≤ |c x y + c y x| * ((U * W y : ℕ):ℝ) :=
          mul_le_mul (le_abs_self _) (Nat.cast_le.mpr he) (Nat.cast_nonneg _) (abs_nonneg _)
        _ = _ := by rw [Nat.cast_mul]; ring
  · have he : amount T x y i = 0 := by
      simp [amount,Trail.miss,T.exact_outside _ _ hx]
    simp [he,hx]

include order edge env in
variable (E) in
theorem sink_bound :
    tally T.input (form c) + (sink E T.input T.packet (2*K)).inputs (form c) ≤
    (sink E T.input T.packet (2*K)).outputs (form c) +
      Fintype.card ι * ((U : ℝ) * exterior c T.core W) := by
  rw [sink_form]
  apply add_le_add_right
  calc
    _ ≤ ∑ _ : ι, (U : ℝ) * exterior c T.core W := by
      refine sum_le_sum fun i _ => ?_
      unfold exterior
      simp only [mul_sum]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => entry c T order edge env x y i
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

#print axioms sink_bound
end Cost
end ErdosWoods.Comparison.Orders.Filtration
