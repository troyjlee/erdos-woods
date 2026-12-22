import SelectedMarks
import Grid.Comparison.SixCollect

/-!
# Stable selected data for the six ratios

All row choices use the same finite set of rational primes. Arbitrary
additional primes are allowed. All threshold estimates below follow
from the ready condition already used in the numerical comparison.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected

namespace Radicals
variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    {q : Ratio} {s : Size} {A : Finset ℕ} (r : Radicals q.value E)

theorem selected_stable (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (large : 28 ≤ log q.b) (hA : ∀ p ∈ A, Nat.Prime p)
    (sumZ : (∑ p ∈ A, (q.z.factorization p:ℝ)*log p) = log q.z) :
    r.Stable (r.selectedFlags A) (r.selectedMarks s) := by
  have low : 36 ≤ s.cut := by cases s <;> decide
  have le : 2^36*q.a ≤ q.b := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) low)).trans small
  have ht := value_lt hq small
  have hf := r.selectedFlags_lower hA sumZ hq le
  have C : 0.01 + 5 * log 2 + 3/2 * log 3 + 3*(r.selectedMarks s).total < 28 * 5/6 := by
    rw [r.selectedMarks_total]
    linarith only [stability_constant s]
  have H := r.stable (r.selectedFlags A).positive (r.selectedMarks s) ht hq.2.1
    (signed_ratio hq) (r.selectedFlags_close A hq ht) large
    (by rwa [Flags.positive_total]) C
  intro u hu
  simpa only [Flags.positive_part,Flags.positive_total] using H u hu

variable {y : ℕ} {j : Row}

theorem row_stable (r : Radicals (Row.ratio y j).value E)
    (hy : Row.Ready y s.cut) (sub : relevant s y ⊆ A) (pr : ∀ p ∈ A, Nat.Prime p) :
    r.Stable (r.selectedFlags A) (r.selectedMarks s) :=
  r.selected_stable (Row.primitive hy.positive j) (Row.small hy j)
    (Row.tall hy j) pr (log_complement hy.positive j ((support_sub s y).trans sub) pr)

end Radicals

namespace Selected
variable {s : Size} {y : ℕ}

abbrev FieldOf (y : ℕ) (j : Row) := Extension (Row.ratio y j).value

theorem row_galois (hy : 0 < y) (j : Row) : IsGalois ℚ (FieldOf y j) :=
  galois (value_ne (Row.primitive hy j))

def radicals (hy : 0 < y) (j : Row) : Radicals (Row.ratio y j).value (FieldOf y j) :=
  (radicals_exist (value_ne (Row.primitive hy j))).some

theorem stable (hy : Row.Ready y s.cut) (j : Row) :
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    let r := radicals hy.positive j
    r.Stable (r.selectedFlags (relevant s y)) (r.selectedMarks s) := by
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  exact (radicals hy.positive j).row_stable hy (Finset.Subset.refl _) (fun _ h => relevant_prime h)

end Selected
#print axioms Selected.stable
end ErdosWoods.Comparison.Orders
