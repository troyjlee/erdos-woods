import SpectralKernelCost

/-!
# Exact signed comparison and error bound for the aggregate auxiliary cost

The mesh error is multiplied by the interaction between different
classes only. Splitting one class into many small intervals therefore
does not add its internal interaction to the error.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}

namespace Schedule
variable (S : Schedule X G I m) {x y : X} {r : I}

variable [Fintype X] [Fintype I] (c : X → X → ℝ)

def Supported : Prop := ∀ x y, c x y ≠ 0 → S.group x = S.group y

def signed := eval c S.signedPair
def mixed := eval c fun x y => if S.tag x = S.tag y then 0 else S.weightPair x y

omit [Fintype I] [Fintype X] in
theorem Supported.closed {S : Schedule X G I m} {c : X → X → ℝ}
    (hc : S.Supported c) (g : G) : ClosedUnder c {x | S.group x = g} := by
  intro x y hh
  have he : S.group x = S.group y := by
    by_cases h : c x y = 0
    · exact (hc y x (by simpa [h] using hh)).symm
    · exact hc x y h
  simp [he]

theorem exact_bill (hn : m = n*d) (hc : S.Supported c) :
    S.bill c n d = J (2*m)/2 * S.signed c +
      2 * (∑ j ∈ range n, defect m (j*d) ((j+1)*d)) * S.mixed c := by
  rw [bill_eq,signed,mixed]
  unfold eval
  generalize he : 2 * (∑ j ∈ range n, defect m (j*d) ((j+1)*d)) = e
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : c x y = 0
  · simp [h]
  rw [S.mesh hn (hc x y h)]
  split
  · ring
  · rw [he]
    ring

theorem bill_bound (hn : m = n*d) (hc : S.Supported c) :
    S.bill c n d ≤ J (2*m)/2 * S.signed c +
      2 * ((d:ℝ)^2 * rank (2*m)) * |S.mixed c| := by
  rw [exact_bill _ _ hn hc]
  apply add_le_add_right
  obtain ⟨h₁,h₂⟩ := total m d n
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by norm_num) h₁)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (abs_nonneg _))

#print axioms exact_bill
#print axioms bill_bound
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
